import G3.Mixture
namespace G3.Exclude
open STape STape.Tm Supply

def Printed (C : Data → Prop) (ls : List Letter) (p : Data) :=
  ∀ a b, ls = a ++ b → C (run b p)

def Written (c : Config) (C : Data → Prop) (p : Data) :=
  Printed C (emit c.A) p ∧ ∀ y ∈ c.ys, Printed C (c.prep y) p

def Allowed (c : Config) (i : Nat) (C : Data → Prop) (p : Data) : Data → Prop
  | .plus j t => (j = some i → p ≠ .stop) ∧ C (.union t p)
  | .h => C (.union .passive p) ∧ Printed C c.stock (.union .passive p)
  | .wr g => C (.union g p) ∧ Written c C (.union g p)
  | _ => True

def Can (c : Config) (i : Nat) (C : Data → Prop) (p q : Data) :=
  ∀ a, Part a p → Allowed c i C q a

def Requested (c : Config) (i : Nat) (C : Data → Prop) (p : Data) : Data → Prop
  | .plus _ t => C t
  | .h => C .passive ∧ Printed C c.stock .passive
  | .wr g => C g ∧ Written c C g
  | .minus t => C t ∧ Can c i C p t
  | _ => True

structure Closed (c : Config) (i : Nat) (C : Data → Prop) : Prop where
  ordinary : ∀ p, C p → Can c i C p p
  ask : ∀ p, C p → ∀ a, Part a p → Requested c i C p a

structure Rules (c : Config) (i : Nat) (C : Data → Prop) (n : Nat) : Prop where
  use : ∀ {f z p q}, Rep c f p → Rep c z q → C q → Can c i C p q → Clear i n (f ⬝ z)
  req : ∀ {f z p q}, Rep c f p → Rep c z q → C q → Part p q → Clear i n (f ⬝ br z)

variable {c : Config} {i n : Nat} {C : Data → Prop} {p q : Data} {t u f z : Tm}

theorem Can.sub (h : Can c i C p q) {a} (e : Part a p) : Can c i C a q :=
  fun _ x => h _ (x.trans e)

theorem Rules.request (h : Rules c i C n) (r : Rep c z q) (k : C q) :
    Clear i n (z ⬝ br z) := h.req r r k .self

theorem actor_ne (j : Option Nat) (e : actor j = tag i) : j = some i := by
  cases j with
  | none => cases e
  | some j =>
    have te : tower j = tower i := (Tm.app.inj e).2
    have inj : ∀ a b, tower a = tower b → a = b := by
      intro a
      induction a with
      | zero => intro b h; cases b <;> cases h; rfl
      | succ a ih =>
        intro b eq
        cases b with
        | zero => cases eq
        | succ b => exact congrArg Nat.succ (ih b (Tm.app.inj eq).2)
    exact congrArg some (inj j i te)

theorem noM {x : Tm} (ne : u ≠ tag i) : ¬ Match i (M u t ⬝ x) := by
  rintro ⟨a,b,e⟩
  exact ne (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2).2

theorem noPos (rz : Rep c z q) {j : Option Nat} (k : j = some i → q ≠ .stop) :
    ¬ Match i (M (actor j) t ⬝ z) := by
  rintro ⟨a,b,e⟩
  have eq : actor j = tag i :=
    (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj e).1).1).2).2
  exact k (actor_ne j eq) (rz.arg (Tm.app.inj e).2)

theorem noReq : ¬ Match i (M u t ⬝ br z) := by
  rintro ⟨a,b,e⟩; cases e

theorem valuations (c : Config) (ls : List Letter) : Values (encoding c ls) := by
  intro b e
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp e
  cases l with
  | make => exact .one (nL c)
  | sign s =>
    cases s with
    | minus => exact nG
    | plus j => exact .one (nActor j)

theorem code_large (c : Config) (ls : List Letter) :
    inQ (Build (encoding c ls)) = true ∧
    Build (encoding c ls) ≠ br (tag i) ∧
    ∀ z, Sealed z → Fails (Build (encoding c ls) ⬝ z) := by
  cases ls with
  | nil => exact ⟨rfl,(by intro e; cases e),fun _ => g_blocks⟩
  | cons a ls =>
    have s := (built _ (valuations c (a::ls)) (by simp [encoding])).1
    exact ⟨s.large,s.noBracket,fun _ sz => s.blocks sz.norm sz.large⟩

theorem snocInd {α : Type} {motive : List α → Prop}
    (nil : motive []) (append_singleton : ∀ l a, motive l → motive (l ++ [a]))
    (l : List α) : motive l := by
  have go : ∀ y : List α, motive y.reverse := by
    intro y
    induction y with
    | nil => exact nil
    | cons a l ih => rw [List.reverse_cons]; exact append_singleton _ _ ih
  simpa using go l.reverse

theorem Rules.build (h : Rules c i C n) (cl : Closed c i C) (r : Rep c z p)
    {ls : List Letter} (s : Printed C ls p) :
    Clear i n (Build (encoding c ls) ⬝ z) := by
  induction ls using snocInd generalizing z p with
  | nil =>
    have k : C p := s [] [] rfl
    have rd := Rep.d r
    exact (g_reflect r.sealedVal (h.use rd rd k (cl.ordinary _ k))).down
  | append_singleton ls a ih =>
    have v := valuations c ls
    let u := Build (encoding c ls)
    let b := a.code c
    have nu : Normal u := nBuild v
    have nb : Normal b := (values_cons.mp (valuations c [a])).1
    have nz := r.sealedVal
    have ss : Printed C ls (a.add p) := by
      intro l l' eq
      subst ls
      simpa [run,List.foldr_append] using s l (l' ++ [a]) (List.append_assoc ..)
    have k := ih (r.attach a) ss
    have cp : C p := s _ [] (List.append_nil _).symm
    obtain ⟨q,ne,fail⟩ := code_large (i := i) c ls
    have sm : Sealed (M u b) := ⟨nM nu nb,by simp [M,br,pair,u,q]⟩
    have se := (r.attach a).sealedVal
    have eq : Build (encoding c (ls ++ [a])) = Push u b := by
      simp [Build,encoding,List.foldl_append,u,b]
    rw [eq]
    apply Clear.down
    apply e_step sm.norm nz.norm
    refine split_blocked (.inl (sm.blocks (.one nz.norm) nz.large)) ?_ (h.request r cp)
    apply Clear.down
    apply m_step nu nb (.one nz.norm) noReq ne
    exact split_blocked (.inl (fail _ se)) k (quiet (.two nz.norm se.norm))

theorem Rules.menuSafe (h : Rules c i C n) (cl : Closed c i C) (r : Rep c z p)
    (s : Written c C p) : Clear i n (c.L ⬝ z) := by
  suffices ∀ ys, (∀ y ∈ ys, Printed C (c.prep y) p) →
      Clear i n (menu c.d ys c.A ⬝ z) from this c.ys s.2
  intro ys
  induction ys with
  | nil =>
    intro _
    have h' := h.build cl r s.1
    rw [enc_emit] at h'
    exact h'
  | cons a ls ih =>
    intro g
    have ha := h.build cl r (g a (.head _))
    rw [enc_prep] at ha
    have m := (menu_safe c ls).1
    have w := (built _ (values_writer c.d a) (by simp [writerCode])).1
    exact (safe_join w m r.sealedVal.norm r.sealedVal.large ha
      (ih (fun _ u => g _ (.tail _ u)))).down

theorem Rules.stockSafe (h : Rules c i C n) (cl : Closed c i C) (r : Rep c z p)
    (s : Printed C c.stock p) : Clear i n (c.h ⬝ z) := by
  have h' := h.build cl r s
  rw [enc_stock] at h'
  exact h'

end G3.Exclude
