import Std

/-!
# Sign readings for the guarded verifier

A word records precisely the signs consumed between two cuts. The two readers
can pair opposite signs, or delete a positive on either side. We work with
finite words and arbitrary continuations, allowing a cut inside a lock.
-/

namespace G3.Reading

abbrev Word := List Bool
abbrev P := true
abbrev N := false
abbrev run (n : Nat) (s : Bool) : Word := List.replicate n s

def bar (w : Word) : Word := w.map Bool.not

@[simp] theorem bar_nil : bar [] = [] := rfl
@[simp] theorem bar_cons (s : Bool) (w : Word) : bar (s :: w) = (!s) :: bar w := rfl
@[simp] theorem bar_length (w : Word) : (bar w).length = w.length := List.length_map _
@[simp] theorem bar_bar (w : Word) : bar (bar w) = w := by
  induction w <;> simp_all
@[simp] theorem bar_append (a b : Word) : bar (a ++ b) = bar a ++ bar b :=
  List.map_append

def wt : Word → Int
  | [] => 0
  | true :: w => 1 + wt w
  | false :: w => -1 + wt w

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_P (w : Word) : wt (true :: w) = 1 + wt w := rfl
@[simp] theorem wt_N (w : Word) : wt (false :: w) = -1 + wt w := rfl

@[simp] theorem wt_append (a b : Word) : wt (a ++ b) = wt a + wt b := by
  induction a with
  | nil => simp
  | cons s a ih => cases s <;> simp [ih, Int.add_assoc]

@[simp] theorem wt_bar (w : Word) : wt (bar w) = -wt w := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [ih] <;> omega

theorem wt_bounds (w : Word) : -(w.length : Int) ≤ wt w ∧ wt w ≤ w.length := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp <;> omega

theorem all_N {w : Word} (h : wt w ≤ -(w.length : Int)) : w = run w.length N := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have := wt_bounds w
    cases s <;> simp at h
    · exact congrArg (List.cons false) (ih (by omega))
    · omega

/-- A complete reading of the two supplied fragments. -/
inductive Reads : Word → Word → Prop
  | nil : Reads [] []
  | left {a b} : Reads a b → Reads (true :: a) b
  | right {a b} : Reads a b → Reads a (true :: b)
  | pair (s : Bool) {a b} : Reads a b → Reads (s :: a) ((!s) :: b)

namespace Reads

variable {a b c d : Word}

theorem swap (h : Reads a b) : Reads b a := by
  induction h with
  | nil => exact nil
  | left _ ih => exact right ih
  | right _ ih => exact left ih
  | pair s _ ih => simpa using pair (!s) ih

theorem append (h : Reads a b) (k : Reads c d) : Reads (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | left _ ih => exact left ih
  | right _ ih => exact right ih
  | pair s _ ih => exact pair s ih

theorem opposite (a : Word) : Reads a (bar a) := by
  induction a with
  | nil => exact nil
  | cons s _ ih => exact pair s ih

/-- A single deletion adds one to the joint weight. A pair adds zero.
Consequently the weight bounds both directions of lag. -/
theorem lag (h : Reads a b) :
    (a.length : Int) - b.length ≤ wt a + wt b ∧
    (b.length : Int) - a.length ≤ wt a + wt b := by
  induction h with
  | nil => simp
  | left _ ih | right _ ih => simp <;> omega
  | pair s _ ih => cases s <;> simp <;> omega

theorem nonneg (h : Reads a b) : 0 ≤ wt a + wt b := by
  have := h.lag
  omega

/-- Cut the reading the first time either prescribed prefix has been consumed. -/
theorem cut (h : Reads (a ++ c) (b ++ d)) :
    (∃ p q, b = p ++ q ∧ Reads a p ∧ Reads c (q ++ d)) ∨
    (∃ p q, a = p ++ q ∧ Reads p b ∧ Reads (q ++ c) d) := by
  induction a generalizing b with
  | nil => exact .inl ⟨[], b, rfl, nil, h⟩
  | cons s a ih =>
    induction b with
    | nil => exact .inr ⟨[], s :: a, rfl, nil, h⟩
    | cons t b jh =>
      simp only [List.cons_append] at h
      cases h with
      | left h =>
        rcases ih (b := t :: b) h with ⟨p,q,e,m,n⟩ | ⟨p,q,e,m,n⟩
        · exact .inl ⟨p,q,e,left m,n⟩
        · exact .inr ⟨true :: p,q,congrArg (List.cons true) e,left m,n⟩
      | right h =>
        rcases jh h with ⟨p,q,e,m,n⟩ | ⟨p,q,e,m,n⟩
        · exact .inl ⟨true :: p,q,congrArg (List.cons true) e,right m,n⟩
        · exact .inr ⟨p,q,e,right m,n⟩
      | pair _ h =>
        rcases ih h with ⟨p,q,e,m,n⟩ | ⟨p,q,e,m,n⟩
        · exact .inl ⟨(!s) :: p,q,congrArg (List.cons (!s)) e,pair s m,n⟩
        · exact .inr ⟨s :: p,q,congrArg (List.cons s) e,pair s m,n⟩

/-- Cut after a fixed advance on the left. -/
theorem cut_left (h : Reads (a ++ c) b) :
    ∃ p q, b = p ++ q ∧ Reads a p ∧ Reads c q := by
  induction a generalizing b with
  | nil => exact ⟨[], b, rfl, nil, h⟩
  | cons s a ih =>
    induction b with
    | nil =>
      simp only [List.cons_append] at h
      cases h with
      | left h =>
        obtain ⟨p,q,e,m,n⟩ := ih h
        exact ⟨p,q,e,left m,n⟩
    | cons t b jh =>
      simp only [List.cons_append] at h
      cases h with
      | left h =>
        obtain ⟨p,q,e,m,n⟩ := ih h
        exact ⟨p,q,e,left m,n⟩
      | right h =>
        obtain ⟨p,q,e,m,n⟩ := jh h
        exact ⟨true :: p,q,congrArg (List.cons true) e,right m,n⟩
      | pair _ h =>
        obtain ⟨p,q,e,m,n⟩ := ih h
        exact ⟨(!s) :: p,q,congrArg (List.cons (!s)) e,pair s m,n⟩

/-- Until the negative run is over, only the initial grant may pay for it. -/
theorem grant {i j : Nat} (h : Reads (run j N ++ a) (run i P ++ N :: b)) :
    ∃ l, j + l ≤ i ∧ Reads a (run l P ++ N :: b) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨0,by omega,h⟩
    | succ j =>
      change Reads (false :: _) (false :: _) at h
      cases h
  | succ i ih =>
    cases j with
    | zero => exact ⟨i+1,by omega,h⟩
    | succ j =>
      change Reads (false :: (run j N ++ a)) (true :: (run i P ++ N :: b)) at h
      cases h with
      | right h =>
        obtain ⟨l,e,m⟩ := ih (j := j+1) h
        exact ⟨l,by omega,m⟩
      | pair _ h =>
        obtain ⟨l,e,m⟩ := ih h
        exact ⟨l,by omega,m⟩

theorem runs (r : Nat) : Reads (run r N) (run r P) := by
  induction r with
  | zero => exact nil
  | succ r ih => exact pair false ih

theorem runs_iff (r : Nat) :
    Reads (run r N ++ a) (run r P ++ N :: b) ↔ Reads a (N :: b) := by
  refine ⟨fun h => ?_, fun h => (runs r).append h⟩
  obtain ⟨l,e,m⟩ := grant h
  have : l = 0 := by omega
  subst l
  exact m

/-- If one lock has just ended, every unread sign on the other is negative. -/
theorem residual {p q : Word} (h : Reads a p)
    (len : a.length = (p ++ q).length) (balance : wt a + wt (p ++ q) = 0) :
    q = run q.length N := by
  have := h.lag
  simp only [List.length_append, wt_append] at len balance
  apply all_N
  omega

theorem run_add (i j : Nat) (s : Bool) : run i s ++ run j s = run (i+j) s := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [Nat.succ_add]
    exact congrArg (List.cons s) ih

/-- The boundary lemma, also for the exchanged intermediate locks. The lock
suffixes need only have equal length and zero combined weight. The negative
run following the grant needs just its first sign. -/
theorem boundary (r : Nat) (hr : 0 < r)
    (len : a.length = b.length) (balance : wt a + wt b = 0) :
    Reads (a ++ (run r N ++ c)) (b ++ (run r P ++ N :: d)) ↔ Reads c (N :: d)
      ∧ Reads a b := by
  constructor
  · intro h
    rcases h.cut with ⟨p,q,e,m,n⟩ | ⟨p,q,e,m,n⟩
    · subst b
      have hq := residual m len balance
      cases q with
      | nil => exact ⟨(runs_iff r).mp n,by simpa using m⟩
      | cons t q =>
        cases r with
        | zero => omega
        | succ r =>
          rw [hq] at n
          change Reads (false :: _) (false :: _) at n
          cases n
    · subst a
      have hq := residual m.swap len.symm (by omega)
      have h' := n
      rw [hq, ← List.append_assoc, run_add] at h'
      obtain ⟨l,hl,_⟩ := grant h'
      have : q = [] := List.length_eq_zero_iff.mp (by omega)
      subst q
      exact ⟨(runs_iff r).mp n,by simpa using m⟩
  · rintro ⟨h,m⟩
    exact m.append ((runs_iff r).mpr h)

theorem bar_boundary (a : Word) (r : Nat) (hr : 0 < r) :
    Reads (a ++ (run r N ++ c)) (bar a ++ (run r P ++ N :: d)) ↔
    Reads c (N :: d) := by
  rw [boundary r hr (by simp) (by simp <;> omega), and_iff_left (opposite a)]

theorem slot {s t : Bool} : Reads [s] [t] ↔ s = P ∨ t = P := by
  constructor
  · intro h
    cases s <;> cases t <;> simp [P] <;> cases h
  · intro h
    cases s <;> cases t <;> simp [P] at h
    · exact pair false nil
    · exact pair true nil
    · exact left (right nil)

/-- Between aligned cuts there can be no two negative slots. Deleting two
positives independently realizes the only non-opposite allowed slot. -/
theorem slot_iff (u v : Word) (s t : Bool) :
    Reads (u ++ s :: v) (bar u ++ t :: bar v) ↔ s = P ∨ t = P := by
  constructor
  · intro h
    have w := h.nonneg
    cases s <;> cases t <;> simp [P] at w ⊢ <;> omega
  · intro h
    exact (opposite u).append ((slot.mpr h).append (opposite v))

end Reads

/-- Each lock is built from two-letter pieces of weight zero. -/
inductive Paired : Word → Prop
  | nil : Paired []
  | cons (s : Bool) {w} : Paired w → Paired (s :: (!s) :: w)

namespace Paired

variable {w a b c : Word}

theorem complement (h : Paired w) : Paired (bar w) := by
  induction h with
  | nil => exact nil
  | cons s _ ih => simpa using cons (!s) ih

theorem zero (h : Paired w) : wt w = 0 := by
  induction h with
  | nil => rfl
  | cons s _ ih => cases s <;> simp [ih]

theorem take (h : Paired w) (n : Nat) : -1 ≤ wt (w.take n) ∧ wt (w.take n) ≤ 1 := by
  induction h generalizing n with
  | nil => simp
  | cons s _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => cases s <;> simp
      | succ n =>
        have := ih n
        cases s <;> simp <;> omega

theorem initial (h : Paired (a ++ b)) : -1 ≤ wt a ∧ wt a ≤ 1 := by
  simpa only [List.take_left] using h.take a.length

theorem fragment (h : Paired (a ++ b ++ c)) : -2 ≤ wt b ∧ wt b ≤ 2 := by
  have x := h.initial
  rw [List.append_assoc] at h
  have y := h.initial
  rw [wt_append] at x
  omega

theorem count_N (h : Paired w) : w.length = 2 * w.count N := by
  induction h with
  | nil => simp
  | cons s _ ih => cases s <;> simp [N] at ih ⊢ <;> omega

end Paired

/-- The prelude after its initial grant, or a lock suffix with its slot. -/
def Preface (u : Word) : Prop := ∀ p q, u = p ++ q → wt p ≤ 3

namespace Preface

variable {u w : Word}

theorem short (h : u.length ≤ 3) : Preface u := by
  rintro p q rfl
  have := wt_bounds p
  rw [List.length_append] at h
  omega

theorem weight (h : Preface u) : wt u ≤ 3 := h u [] (by simp)

theorem slot {a b : Word} (h : Paired (a ++ b)) (s : Bool) : Preface (b ++ [s]) := by
  intro p q e
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,f⟩ | ⟨t,rfl,_⟩
  · have x := congrArg List.length f
    simp only [List.length_cons, List.length_nil, List.length_append] at x
    have := wt_bounds t
    have k : Paired (a ++ b ++ []) := by simpa using h
    have := k.fragment
    rw [wt_append]
    omega
  · rw [← List.append_assoc] at h
    exact Int.le_trans h.fragment.2 (by decide)

theorem through_lock {p q : Word} (f : Preface u) (l : Paired w)
    (e : u ++ w = p ++ q) : wt p ≤ 5 := by
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
  · have := f.weight
    have := l.initial
    rw [wt_append]
    omega
  · exact Int.le_trans (f p t rfl) (by decide)

end Preface

/-- A consecutive stretch of 128 opposite pairs within a reading. -/
def Block (a b : Word) : Prop :=
  ∃ p q x s t, a = p ++ x ++ s ∧ b = q ++ bar x ++ t ∧
    x.length = 128 ∧ Reads p q ∧ Reads s t

theorem Block.prepend {a b c d : Word} (h : Block c d) (r : Reads a b) :
    Block (a ++ c) (b ++ d) := by
  obtain ⟨p,q,x,s,t,rfl,rfl,e,m,n⟩ := h
  exact ⟨a ++ p,b ++ q,x,s,t,by simp,by simp,e,r.append m,n⟩

namespace Reads

variable {a b : Word}

/-- If every stretch is short, the initial paired stretch has length at most
127 and the remaining left advance is at most 128 times the joint weight. -/
private theorem stretches (h : Reads a b) :
    Block a b ∨ ∃ x s t, a = x ++ s ∧ b = bar x ++ t ∧ Reads s t ∧
      x.length < 128 ∧ (s.length : Int) ≤ 128 * (wt a + wt b) := by
  induction h with
  | nil => exact .inr ⟨[],[],[],rfl,rfl,nil,by simp,by simp⟩
  | @left a b h ih =>
    rcases ih with k | ⟨x,s,t,rfl,rfl,_,l,w⟩
    · exact .inl (k.prepend (left nil))
    · refine .inr ⟨[],_,_,rfl,rfl,left h,by simp,?_⟩
      simp only [List.length_cons, List.length_append, wt_P]
      omega
  | @right a b h ih =>
    rcases ih with k | ⟨x,s,t,rfl,rfl,_,l,w⟩
    · exact .inl (k.prepend (right nil))
    · refine .inr ⟨[],x ++ s,_,rfl,rfl,right h,by simp,?_⟩
      simp only [List.length_append, wt_P]
      omega
  | pair u _ ih =>
    rcases ih with k | ⟨x,s,t,rfl,rfl,n,l,w⟩
    · exact .inl (k.prepend (pair u nil))
    · by_cases e : (u :: x).length = 128
      · exact .inl ⟨[],[],u :: x,s,t,rfl,rfl,e,nil,n⟩
      · refine .inr ⟨u :: x,s,t,rfl,rfl,n,by simp at e ⊢; omega,?_⟩
        cases u <;> simp only [Bool.not_true, Bool.not_false, wt_P, wt_N] <;> omega

theorem long_block (h : Reads a b)
    (big : (a.length : Int) ≥ 128 * (wt a + wt b + 1)) : Block a b := by
  rcases h.stretches with k | ⟨x,s,t,rfl,_,_,l,w⟩
  · exact k
  · rw [List.length_append] at big
    omega

end Reads

/-- The only finite factor condition used here. At any occurrence of
128 opposite letters, the locks are complementary and the offsets agree. -/
def Separated (x y : Word) : Prop :=
  ∀ a b u c d : Word, x = a ++ u ++ c → y = b ++ bar u ++ d → u.length = 128 →
    y = bar x ∧ a.length = b.length

theorem Separated.swap {x y : Word} (h : Separated x y) : Separated y x := by
  intro a b u c d e f g
  obtain ⟨r,l⟩ := h b a (bar u) d c f (by simpa using e) (by simpa using g)
  exact ⟨by simp [r],l.symm⟩

/-- The alignment witness includes actual readings on both sides of the
cut. In particular it can be iterated or handed to the boundary theorem. -/
def Aligned (f x c g y d : Word) : Prop :=
  y = bar x ∧ ∃ p s, x = p ++ s ∧ 128 ≤ p.length ∧ 128 ≤ s.length ∧
    Reads (f ++ p) (g ++ bar p) ∧ Reads (s ++ c) (bar s ++ d)

theorem Aligned.swap {f x c g y d : Word} (h : Aligned f x c g y d) :
    Aligned g y d f x c := by
  obtain ⟨rfl,p,s,rfl,l,u,m,n⟩ := h
  exact ⟨by simp,bar p,bar s,by simp,by simpa,by simpa,
    by simpa using m.swap,by simpa using n.swap⟩

structure Lock (w : Word) : Prop where
  paired : Paired w
  size : w.length = 6000

theorem Lock.complement {w : Word} (h : Lock w) : Lock (bar w) :=
  ⟨h.paired.complement,by simp [h.size]⟩

namespace Reads

variable {f g x y c d : Word}

private theorem align_left {w tail : Word}
    (F : Preface f) (G : Preface g) (len : g.length ≤ f.length + 3)
    (X : Lock x) (Y : Lock y) (sep : Separated x y)
    (e : g ++ y = w ++ tail) (h : Reads (f ++ x) w) (k : Reads c (tail ++ d)) :
    Aligned f x c g y d := by
  obtain ⟨x₀,r,dx,lx⟩ : ∃ x₀ r, x = x₀ ++ r ∧ x₀.length = 256 :=
    ⟨x.take 256,x.drop 256,(List.take_append_drop _ _).symm,by simp [X.size]⟩
  rw [dx, ← List.append_assoc] at h
  obtain ⟨v,w',rfl,m,n⟩ := h.cut_left
  rw [List.append_assoc] at e
  have fv := F.through_lock X.paired (show f ++ x = (f ++ x₀) ++ r by simp [dx])
  have gv := G.through_lock Y.paired e
  have lag := m.lag
  rw [List.length_append] at lag
  obtain ⟨y₀,rfl,dy⟩ : ∃ y₀, v = g ++ y₀ ∧ y = y₀ ++ (w' ++ tail) := by
    rcases List.append_eq_append_iff.mp e with h' | ⟨t,e',_⟩
    · exact h'
    · have l := congrArg List.length e'
      rw [List.length_append] at l
      omega
  have ry : Paired (y₀ ++ w' ++ tail) := by
    rw [List.append_assoc, ← dy]
    exact Y.paired
  have big : (r.length : Int) ≥ 128 * (wt r + wt w' + 1) := by
    have lr := X.size
    rw [dx, List.length_append] at lr
    have p : Paired (x₀ ++ r ++ []) := by simpa [← dx] using X.paired
    have := p.fragment
    have := ry.fragment
    omega
  obtain ⟨p,q,z,s,t,rfl,rfl,lz,m',n'⟩ := n.long_block big
  have ex : x = (x₀ ++ p) ++ z ++ s := by simp [dx]
  have ey : y = (y₀ ++ q) ++ bar z ++ (t ++ tail) := by simp [dy]
  obtain ⟨eq,off⟩ := sep _ _ _ _ _ ex ey lz
  have both : bar (x₀ ++ p) ++ bar (z ++ s) = (y₀ ++ q) ++ (bar z ++ (t ++ tail)) := by
    rw [List.append_assoc] at ex ey
    rw [← bar_append, ← ex, ← eq, ey]
  have lo : (bar (x₀ ++ p)).length = (y₀ ++ q).length := by simpa using off
  have ep := List.append_inj_left both lo
  have es := List.append_inj_right both lo
  refine ⟨eq,x₀ ++ p,z ++ s,by simp [dx],by simp [lx] <;> omega,by simp [lz],?_,?_⟩
  · rw [ep]
    simpa only [List.append_assoc] using m.append m'
  · rw [es]
    simpa only [List.append_assoc] using ((opposite z).append n').append k

theorem align (F : Preface f) (G : Preface g)
    (fg : f.length ≤ g.length + 3) (gf : g.length ≤ f.length + 3)
    (X : Lock x) (Y : Lock y) (sep : Separated x y)
    (h : Reads ((f ++ x) ++ c) ((g ++ y) ++ d)) : Aligned f x c g y d := by
  rcases h.cut with ⟨p,q,e,m,n⟩ | ⟨p,q,e,m,n⟩
  · exact align_left F G gf X Y sep e m n
  · exact (align_left G F fg Y X sep.swap e m.swap n.swap).swap

end Reads

/-- A protected continuation forces simultaneous completion of any
complementary lock suffixes. -/
def Protected (c d : Word) : Prop :=
  ∀ s, Reads (s ++ c) (bar s ++ d) → Reads c d

theorem Protected.swap {c d : Word} (h : Protected c d) : Protected d c := by
  intro s k
  exact (h (bar s) (by simpa using k.swap)).swap

theorem protected_runs (r : Nat) (hr : 0 < r) (a b : Word) :
    Protected (run r N ++ a) (run r P ++ N :: b) := by
  intro s h
  exact (Reads.runs_iff r).mpr ((Reads.bar_boundary s r hr).mp h)

/-- Write one copy of the separator lock after every slot. -/
def slots (lock : Word) : Word → Word
  | [] => []
  | s :: ss => s :: (lock ++ slots lock ss)

inductive Compatible : Word → Word → Prop
  | nil : Compatible [] []
  | cons {s t : Bool} {ss ts : Word} :
    (s = P ∨ t = P) → Compatible ss ts → Compatible (s :: ss) (t :: ts)

theorem Compatible.read {ss ts : Word} (h : Compatible ss ts) (lock : Word) :
    Reads (slots lock ss) (slots (bar lock) ts) := by
  induction h with
  | nil => exact Reads.nil
  | cons h _ ih =>
    exact (Reads.slot.mpr h).append ((Reads.opposite lock).append ih)

namespace Reads

variable {u v H ss ts c d : Word}

/-- Soundness and completeness across *all* slots, starting at any equal
offset inside the previous pair of locks. -/
theorem slots_iff (old : Paired (u ++ v)) (lock : Lock H)
    (sep : Separated H (bar H)) (len : ss.length = ts.length)
    (stop : Protected c d) :
    Reads (v ++ (slots H ss ++ c)) (bar v ++ (slots (bar H) ts ++ d)) ↔
      Compatible ss ts ∧ Reads c d := by
  constructor
  · induction ss generalizing ts u v with
    | nil =>
      cases ts with
      | nil => exact fun h => ⟨.nil,stop v h⟩
      | cons _ _ => simp at len
    | cons s ss ih =>
      cases ts with
      | nil => simp at len
      | cons t ts =>
        intro h
        have next : Reads (((v ++ [s]) ++ H) ++ (slots H ss ++ c))
            (((bar v ++ [t]) ++ bar H) ++ (slots (bar H) ts ++ d)) := by
          simpa [slots] using h
        obtain ⟨_,p,q,eq,_,_,first,rest⟩ :=
          align (Preface.slot old s)
            (Preface.slot (a := bar u) (b := bar v)
              (by simpa using old.complement) t)
            (by simp) (by simp) lock lock.complement sep next
        have test := (slot_iff v p s t).mp (by simpa using first)
        have paired : Paired (p ++ q) := by rw [← eq]; exact lock.paired
        obtain ⟨all,final⟩ := ih paired (by simpa using len) rest
        exact ⟨.cons test all, final⟩
  · rintro ⟨ok,r⟩
    exact (opposite v).append ((ok.read H).append r)

end Reads

def lead (mark : Bool) : Word := N :: P :: (if mark then [P] else [])

def preA (L : Nat) (mark : Bool) : Word := run L P ++ lead mark
def preB (L : Nat) : Word := run L N ++ [P,N]

theorem lead_short (mark : Bool) : (lead mark).length ≤ 3 := by
  cases mark <;> decide

namespace Reads

variable {J K H ss ts c d : Word}

theorem leading (mark : Bool) : Reads (lead mark) [P,N] := by
  cases mark
  · exact pair false (pair true nil)
  · exact pair false (pair true (left nil))

theorem prelude_iff (L : Nat) (mark : Bool) :
    Reads (preA L mark ++ c) (preB L ++ d) ↔ Reads (lead mark ++ c) ([P,N] ++ d) := by
  rw [preA,preB,List.append_assoc,List.append_assoc]
  constructor
  · intro h
    exact ((runs_iff (a := [P,N] ++ d) (b := P :: ((if mark then [P] else []) ++ c))
      L).mp h.swap).swap
  · intro h
    exact (runs L).swap.append h

/-- A whole token, from the start of the preludes to a protected continuation.
An empty slot list gives the corresponding separator passage. -/
theorem token_iff (L : Nat) (mark : Bool)
    (first : Lock J) (second : Lock K) (sep₁ : Separated J K)
    (lock : Lock H) (sep₂ : Separated H (bar H)) (len : ss.length = ts.length)
    (stop : Protected c d) :
    Reads (preA L mark ++ (J ++ (slots H ss ++ c)))
          (preB L ++ (K ++ (slots (bar H) ts ++ d))) ↔
      K = bar J ∧ Compatible ss ts ∧ Reads c d := by
  rw [prelude_iff, ← List.append_assoc (lead mark) J, ← List.append_assoc [P,N] K]
  constructor
  · intro h
    have sf := lead_short mark
    have sg : ([P,N] : Word).length ≤ 3 := by decide
    obtain ⟨e,p,q,eq,_,_,_,rest⟩ :=
      align (Preface.short sf) (Preface.short sg)
        (by omega) (by omega) first second sep₁ h
    have pa : Paired (p ++ q) := by rw [← eq]; exact first.paired
    exact ⟨e,(slots_iff pa lock sep₂ len stop).mp rest⟩
  · rintro ⟨rfl,ok,k⟩
    exact ((leading mark).append (opposite J)).append ((ok.read H).append k)

/-- Every short ending opposite a whole first lock is impossible. -/
theorem no_short {f x a b : Word} (small : f.length ≤ 3) (X : Lock x)
    (short : b.length ≤ 3) : ¬Reads ((f ++ x) ++ a) b := by
  intro h
  obtain ⟨p,q,rfl,m,_⟩ := h.cut_left
  have lag := m.lag
  rw [List.length_append,wt_append,X.paired.zero,X.size] at lag
  rw [List.length_append] at short
  have := wt_bounds p
  have := Int.le_trans (wt_bounds f).2 (Int.ofNat_le.mpr small)
  omega

theorem dummy_excludes_lock (L : Nat) (mark : Bool) (first : Lock J) :
    ¬Reads (preA L mark ++ (J ++ c)) (preB L ++ [N]) := by
  rw [prelude_iff, ← List.append_assoc]
  exact no_short (lead_short mark) first (by decide)

theorem mark_excludes_lock (L : Nat) (mark : Bool) (second : Lock K) :
    ¬Reads (preA L mark) (preB L ++ (K ++ d)) := by
  intro h
  have m := (prelude_iff (c := []) L mark).mp (by simpa using h)
  rw [List.append_nil, ← List.append_assoc] at m
  exact no_short (by decide) second (lead_short mark) m.swap

theorem dummy_iff (L : Nat) (mark : Bool) :
    Reads (preA L mark) (preB L ++ [N]) ↔ mark = true := by
  have e := prelude_iff (c := []) (d := [N]) L mark
  rw [List.append_nil, List.append_nil] at e
  rw [e]
  cases mark
  · simp only [Bool.false_eq_true, iff_false]
    intro h
    have w := h.nonneg
    simp [lead,N,P] at w
  · exact ⟨fun _ => rfl, fun _ => pair false (pair true (pair true nil))⟩

end Reads

/-! ## Realizing a finite vertical test with sign slots -/

namespace Coding

variable {α β : Type} [DecidableEq α]

/-- The first A sign may indicate the final header. Each label then
gets one negative on its own A slot. All optional padding is positive. -/
def rowA (labels : List α) (x : α) (flag : Bool) (n : Nat) : Word :=
  flag :: (labels.map (fun a => decide (x ≠ a)) ++ run n P)

/-- A B label contributes a negative exactly on the forbidden partners.
Its padding is unrestricted, allowing extra negatives at B headers. -/
def rowB (labels : List α) (allowed : α → β → Bool) (y : β) (pad : Word) : Word :=
  P :: (labels.map (fun a => allowed a y) ++ pad)

theorem same_length (labels : List α) (allowed : α → β → Bool) (x : α)
    (y : β) (flag : Bool) (pad : Word) :
    (rowA labels x flag pad.length).length = (rowB labels allowed y pad).length := by
  simp [rowA,rowB,run]

private theorem cons_iff {s t : Bool} {a b : Word} :
    Compatible (s :: a) (t :: b) ↔ (s = P ∨ t = P) ∧ Compatible a b := by
  constructor
  · rintro (_ | ⟨h,r⟩)
    exact ⟨h,r⟩
  · exact fun ⟨h,r⟩ => .cons h r

private theorem pad_ok (pad : Word) : Compatible (run pad.length P) pad := by
  induction pad with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.inl rfl) ih

private theorem table (labels : List α) (allowed : α → β → Bool) (x : α)
    (y : β) (pad : Word) :
    Compatible (labels.map (fun a => decide (x ≠ a)) ++ run pad.length P)
      (labels.map (fun a => allowed a y) ++ pad) ↔
      (x ∈ labels → allowed x y = true) := by
  induction labels with
  | nil => simp [pad_ok]
  | cons a labels ih =>
    simp only [List.map_cons, List.cons_append, cons_iff, ih, List.mem_cons]
    by_cases h : x = a
    · subst a
      simp [P]
      exact fun h _ => h
    · simp [P,h]

/-- A slot for every possible A label realizes any Boolean vertical test. -/
theorem compatible_iff {labels : List α} {x : α} (hx : x ∈ labels)
    (allowed : α → β → Bool) (y : β) (flag : Bool) (pad : Word) :
    Compatible (rowA labels x flag pad.length) (rowB labels allowed y pad) ↔
      allowed x y = true := by
  rw [rowA,rowB,cons_iff,table]
  simp [hx]

end Coding

end G3.Reading




