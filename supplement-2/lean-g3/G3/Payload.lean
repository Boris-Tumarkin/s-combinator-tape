import G3.Physical

/-!
A decoder for the exposed slot strings of a final packet row. The input
contains the A header and each non-suffix cell with its role bit. The
fixed final two blank cells are implicit. No machine rules are consulted.
-/
namespace G3.PacketRows.Payload
open Orbit Horizontal Vertical
open Reading (Word)

variable {m n : Nat} {M : Machine m n} {x : Config m n} {z : Strip m n}

private def select (side : Bool) : Key m n → Option (Data m n)
  | .data a => if side then some a else none
  | .recordB b => if side then none else some b
  | _ => none

/-- Take the first zero on a data-recording slot for this role. -/
private def search (side : Bool) : List (Key m n) → Word → Option (Data m n)
  | k::ks, b::bs =>
      if b then search side ks bs else
        match select side k with
        | some d => some d
        | none => search side ks bs
  | _,_ => none

private theorem search_ok (side : Bool) (d : Data m n) (f : Key m n → Bool)
    (keys : List (Key m n)) (j : Key m n) (e : select side j = some d)
    (z : f j = false) (seen : j ∈ keys)
    (correct : ∀ k a, select side k = some a → f k = false → a = d) :
    search side keys (keys.map f) = some d := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.map_cons,search]
    cases t : f k with
    | true =>
      apply ih
      rcases List.mem_cons.mp seen with rfl|h
      · rw [z] at t; contradiction
      · exact h
    | false =>
      cases r : select side k with
      | none =>
        apply ih
        rcases List.mem_cons.mp seen with rfl|h
        · rw [e] at r; contradiction
        · exact h
      | some a => exact congrArg some (correct _ _ r t)

def read (m n : Nat) (side : Bool) (w : Word) : Option (Data m n) :=
  search side Table.entries w.tail

theorem readA (l : Label m n) : read m n true (slotsA l) = some l.datum := by
  apply search_ok true l.datum (signA l) Table.entries (.data l.datum) rfl
    (by simp [signA]) (Table.covers _)
  intro k a e t
  cases k <;> simp_all [select,signA]

theorem readB (l : Label m n) : read m n false (slotsB l) = some l.datum := by
  apply search_ok false l.datum (signB l) Table.entries (.recordB l.datum) rfl
    (by simp [signB]) (Table.covers _)
  intro k a e t
  cases k <;> simp_all [select,signB]

abbrev Payload := Word × List (Bool × Word)

def sample (M : Machine m n) (a : Token m n) : Bool × Word :=
  if a.role then (true,slotsA a.A) else (false,slotsB (a.B M))

def expose (M : Machine m n) (z : Strip m n) : Payload :=
  (slotsA (z.atPos 0).A,
   List.ofFn (fun i : Fin z.len => sample M (z.atPos (i.val+1))))

def cell (m n : Nat) (w : Bool × Word) : Cell n :=
  match (read m n w.1 w.2) with
  | some ⟨_,_,.inr (a,b),.inr (u,v),_⟩ => ⟨a,b,u,v⟩
  | _ => ⟨none,none,none,none⟩

private theorem sample_cell (M : Machine m n) (a : Token m n) (h : a.shape = .body) :
    cell m n (sample M a) = a.cell := by
  cases e : a.role <;>
    simp [cell,sample,e,readA,readB,Token.A,Token.B,Token.datum,h]

def project (m n : Nat) (p : Payload) (f : Cell n → Sym n) : Tape n :=
  p.2.map (fun t => f (cell m n t))

theorem project_exposed (h : Solid M z) (f : Cell n → Sym n) :
    project m n (expose M z) f = z.project f := by
  unfold project expose Strip.project
  rw [List.map_ofFn]
  congr 1
  funext i
  exact congrArg f (sample_cell M _ (h.body i.isLt))

/-- The two controls and the proposed top determine the numerical tag.
The time index is recovered from the token count and the input width. -/
def report (m n w : Nat) (p : Payload) :
    Option (Nat × Nat × Config m n × Config m n) :=
  match read m n true p.1 with
  | some ⟨_,_,.inl q,.inl r,some claim⟩ =>
    some ((p.2.length + 3 - w - 4)/4,Machine.tag q claim,
      ⟨q,decode (project m n p Cell.x),decode (project m n p Cell.y)⟩,
      ⟨r,decode (project m n p Cell.u),decode (project m n p Cell.v)⟩)
  | _ => none

theorem read_report (h : Last M x z) {j : Nat} (e : (z.atPos 0).head.mark = some j) :
    report m n (width x) (expose M z) =
      some ((z.width - width x - 4)/4,j,z.raw.row.cfg,z.raw.prediction) := by
  have k : (z.atPos 0).head.kind = .F := h.sound.2.1
  obtain ⟨p,_,d,t,c⟩ := h
  have s := c.symm.solid p t.packed
  have l : (expose M z).2.length + 3 = z.width := by
    simp only [expose,List.length_ofFn,Strip.len]
    have := s.size
    omega
  have head : read m n true (expose M z).1 =
      some ⟨.F,.header,.inl (z.atPos 0).head.old,.inl (z.atPos 0).head.new,
        some (z.atPos 0).head.claim⟩ := by
    rw [show (expose M z).1 = slotsA (z.atPos 0).A from rfl,readA]
    simp [Token.A,Token.datum,s.head0,Token.kind,k]
  rw [Header.mark,k] at e
  rw [report,head,l]
  simp only [project_exposed s]
  rw [← Option.some.inj e]
  rfl

theorem correct (h : Last M x z) {j : Nat} (e : (z.atPos 0).head.mark = some j) :
    let t := (z.width - width x - 4)/4
    let old := run M.step x t
    report m n (width x) (expose M z) = some (t,j,old,M.step old) ∧
      j = Machine.tag old.control (M.top old) := by
  obtain ⟨a,b,g⟩ := PacketRows.event_iff.mp
    (show Event M x _ j z.raw.row.cfg z.raw.prediction from ⟨z,h,rfl,e,rfl,rfl⟩)
  rw [read_report h e,b,a]
  rw [a] at g
  exact ⟨rfl,g⟩

end G3.PacketRows.Payload
