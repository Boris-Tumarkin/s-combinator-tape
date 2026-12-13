import G3.Physical

/-!
An effective packet palette. The graph is enumerated by a Cartesian
product and filtered by the local predicates, without any search over
computations. It can contain unreachable edges and redundant encodings.
-/
namespace G3.PacketRows
open Orbit Horizontal Horizontal.Raw Vertical Vertical.Table

variable {m n : Nat}

instance : Table (Header m n) :=
  ⟨(entries (α := Kind × Control m × Sym n × Control m)).map
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩),by
    rintro ⟨k,q,s,r⟩
    exact List.mem_map.mpr ⟨(k,q,s,r),covers _,rfl⟩⟩

instance : Table Shape := ⟨[.header,.body,.pen,.last],by intro x; cases x <;> simp⟩

instance : Table (Cell n) :=
  ⟨(entries (α := Sym n × Sym n × Sym n × Sym n)).map
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩),by
    rintro ⟨x,y,u,v⟩
    exact List.mem_map.mpr ⟨(x,y,u,v),covers _,rfl⟩⟩

instance : Table (Guesses n) :=
  ⟨(entries (α := Guess n × Guess n)).map (fun p b => if b then p.1 else p.2),by
    intro g
    exact List.mem_map.mpr ⟨(g true,g false),covers _,by funext b; cases b <;> rfl⟩⟩

instance : Table (Token m n) :=
  ⟨(entries (α := Header m n × Shape × Cell n × ControlState n × ControlState n ×
      Bool × Guesses n)).map (fun p =>
      ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩),by
    rintro ⟨h,s,c,i,j,b,g⟩
    exact List.mem_map.mpr ⟨(h,s,c,i,j,b,g),covers _,rfl⟩⟩

instance (c : Cursor n) : Decidable c.clear := by
  cases c <;> unfold Cursor.clear <;> infer_instance

instance (s : ControlState n) : Decidable s.accept := by
  unfold ControlState.accept
  infer_instance

instance (M : Machine m n) (a : Token m n) : Decidable (a.legal M) := by
  unfold Token.legal
  cases a.shape <;> infer_instance

instance (M : Machine m n) (a b : Token m n) : Decidable (Glued M a b) := by
  unfold Glued
  infer_instance

private def same (f g : Guesses n) : Prop := f true = g true ∧ f false = g false

instance (f g : Guesses n) : Decidable (f = g) := by
  letI : Decidable (same f g) := by unfold same; infer_instance
  apply decidable_of_iff (same f g)
  exact ⟨fun h => funext (fun b => by cases b; exact h.2; exact h.1),by rintro rfl; exact ⟨rfl,rfl⟩⟩

/-- A variable packet consists of an A,B pair and, at a nonterminal Q
end, the extra D header. The final pair is kept apart. -/
abbrev Packet (m n : Nat) := Token m n × Token m n × Option (Token m n)

def HasHeader (M : Machine m n) (a : Token m n) : Option (Token m n) → Prop
  | none => False
  | some h => h.legal M ∧ h.role = false ∧ h.shape = .header ∧ a.kind.Next h.kind

def Allowed (M : Machine m n) (p : Packet m n) : Prop :=
  p.1.kind ≠ .I ∧ p.1.legal M ∧ p.2.1.legal M ∧
  p.1.role = true ∧ p.2.1.role = false ∧
  Glued M p.1 p.2.1 ∧ p.1.guess = p.2.1.guess ∧
  if p.2.1.shape = .last ∧ roleA p.1.kind 0 = true then HasHeader M p.1 p.2.2
  else p.2.2.isNone = true

instance (M : Machine m n) (a : Token m n) (o : Option (Token m n)) :
    Decidable (HasHeader M a o) := by
  cases o <;> unfold HasHeader <;> infer_instance

instance (M : Machine m n) (p : Packet m n) : Decidable (Allowed M p) := by
  unfold Allowed
  infer_instance

def palette (M : Machine m n) : List (Packet m n) :=
  entries.filter (fun p => decide (Allowed M p))

theorem mem_palette {M : Machine m n} {p : Packet m n} :
    p ∈ palette M ↔ Allowed M p := by simp [palette]

theorem no_second {M : Machine m n} {a b c : Token m n}
    (h : (a,b,some c) ∈ palette M) : c.kind ≠ .S := by
  obtain ⟨i,_,_,_,_,_,_,e⟩ := mem_palette.mp h
  split at e
  · have t : a.kind.Next c.kind := e.2.2.2
    intro k
    rw [k] at t
    have f : ∀ k : Kind, k.Next .S → k = .I := by intro k z; cases z; rfl
    exact i (f _ t)
  · contradiction

theorem no_terminal {M : Machine m n} {a b : Token m n} {c : Option (Token m n)}
    (h : (a,b,c) ∈ palette M) (l : b.shape = .last) : a.kind ≠ .F := by
  intro k
  have t := (mem_palette.mp h).2.2.2.2.2.2.2
  have j : b.shape = .last ∧ roleA a.kind 0 = true := ⟨l,by rw [k]; decide⟩
  rw [ite_eq_left j] at t
  cases c with
  | none => contradiction
  | some c =>
    have u : a.kind.Next c.kind := t.2.2.2
    rw [k] at u
    cases u

/-- Output extension of a row in the packet writer. The special terminal
option omits the last pair, which is the fixed bottom instead. -/
def Uses (M : Machine m n) (a : Strip m n) (nextD : Option (Token m n)) (terminal : Bool) : Prop :=
  ∀ i, i+1 < a.width → (a.atPos i).role = true → (terminal = true → i+2 ≠ a.width) →
    (a.atPos i,a.atPos (i+1),if i+2 = a.width then nextD else none) ∈ palette M

variable {M : Machine m n} {a b : Strip m n} {u v : Raw m n} {g f : Assignment n}

theorem uses (p : Packed M a) (ni : ∀ i, i < a.width → (a.atPos i).kind ≠ .I)
    {o : Option (Token m n)} {t : Bool}
    (last : ∀ i, i+2 = a.width → t = false →
      if roleA (a.atPos i).kind 0 then HasHeader M (a.atPos i) o else o.isNone = true) :
    Uses M a o t := by
  intro i hi r stop
  have h : i < a.width := by omega
  obtain ⟨l,e⟩ := p.packet _ hi r
  rw [mem_palette]
  refine ⟨ni i h,p.legal _ h,p.legal _ hi,r,by rw [p.flip _ hi,r]; rfl,l,e,?_⟩
  by_cases y : i+2 = a.width
  · have tf : t = false := by cases t; rfl; exact (stop rfl y).elim
    simpa only [(p.last _ hi).mpr y,true_and,ite_eq_left y] using last i y tf
  · have k : (a.atPos (i+1)).shape ≠ .last := fun z => y ((p.last _ hi).mp z)
    simp [y,k]

theorem useD (v : Valid M u) (g : Assignment n) (ni : u.head.kind ≠ .I)
    (role : roleA u.head.kind 0 = false) : Uses M (make M u g) none false := by
  apply uses (make_packed v g) (fun _ _ => ni)
  intro i _ _
  change (if roleA u.head.kind 0 then _ else _)
  rw [role]
  exact rfl

theorem useQ (p : Valid M u) (q : Valid M v) (g f : Assignment n) (ni : u.head.kind ≠ .I)
    (role : roleA u.head.kind 0 = true) (side : roleA v.head.kind 0 = false)
    (k : u.head.kind.Next v.head.kind) :
    Uses M (make M u g) (some ((make M v f).atPos 0)) false := by
  apply uses (make_packed p g) (fun _ _ => ni)
  intro i _ _
  rw [ite_eq_left (show roleA ((make M u g).atPos i).kind 0 = true from role)]
  have h := make_packed q f
  exact ⟨h.legal _ h.pos,(token_role q f h.pos).trans side,(h.head _ h.pos).mpr rfl,k⟩

theorem useF (p : Valid M u) (g : Assignment n) (k : u.head.kind = .F) :
    Uses M (make M u g) none true := by
  have ni : u.head.kind ≠ .I := by rw [k]; intro h; contradiction
  exact uses (make_packed p g) (fun _ _ => ni) (fun _ _ t => by contradiction)

end G3.PacketRows
