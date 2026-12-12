/-
Stage 5, part 1.  Subtrees at addresses, derivations with recorded clause uses, and the
top-down path reader, for an arbitrary clause set.

The paper's output paragraph (Section 5, "Output") says: "From these flags a top-down reader
follows a successful path and emits the finite transition output at the next boundary."  The
paper does not define the reader further.  The definitions in this file are this
formalization's reading of that sentence; they are not text of the paper.

* `walk μ cl t e` starts at the node `t` with the test `e` and goes down.  At a named flag it
  takes the first clause that holds, at a disjunction the first alternative that holds, at a
  label test it enters the left child if the walk continues there and otherwise the right
  child.  It returns the last named flag on that path with the node where it was evaluated.
  It uses only the flags `holds` at the nodes it visits.
* `Der μ cl Q t e` is a derivation of the test `e` at `t` (as `holds`) in which every use of a
  clause `c` for a named flag `n` at a node `x` satisfies `Q n c x`.  It serves to state facts
  about every successful path.
-/
import STape.Lemma6
namespace STape
open Tm

variable {α : Type} {μ : Mode} {cl : α → List (Clause α)}

/-! ### Subtrees at addresses -/

/-- The subtree at an address (`false` = left child, `true` = right child).  Total: at a leaf
the rest of the address is ignored. -/
def Tm.child : Tm → Bool → Tm
  | S, _ => S
  | app l _, false => l
  | app _ r, true => r

def Tm.sub (t : Tm) (a : List Bool) : Tm := a.foldl Tm.child t

@[simp] theorem Tm.sub_nil (t : Tm) : t.sub [] = t := rfl

@[simp] theorem Tm.sub_leaf (a : List Bool) : Tm.sub S a = S := by
  induction a with
  | nil => rfl
  | cons c a ih => exact ih

@[simp] theorem Tm.sub_false (l r : Tm) (a : List Bool) : (l ⬝ r).sub (false :: a) = l.sub a :=
  rfl

@[simp] theorem Tm.sub_true (l r : Tm) (a : List Bool) : (l ⬝ r).sub (true :: a) = r.sub a :=
  rfl

theorem Tm.sub_append (t : Tm) (a b : List Bool) : t.sub (a ++ b) = (t.sub a).sub b := by
  induction a generalizing t with
  | nil => simp
  | cons c a ih =>
    cases t with
    | S => simp
    | app l r => cases c <;> simp [ih]

theorem Tm.sub_size_le (t : Tm) (a : List Bool) : (t.sub a).size ≤ t.size := by
  induction a generalizing t with
  | nil => simp
  | cons c a ih =>
    cases t with
    | S => simp
    | app l r =>
      cases c
      · have := ih l
        simp only [Tm.sub_false, Tm.size]
        omega
      · have := ih r
        simp only [Tm.sub_true, Tm.size]
        omega

/-- A subtree at a nonempty address of an application is strictly smaller. -/
theorem Tm.sub_size_lt (l r : Tm) (c : Bool) (a : List Bool) :
    ((l ⬝ r).sub (c :: a)).size < (l ⬝ r).size := by
  cases c
  · have := Tm.sub_size_le l a
    simp only [Tm.sub_false, Tm.size]
    omega
  · have := Tm.sub_size_le r a
    simp only [Tm.sub_true, Tm.size]
    omega

/-! ### Derivations with recorded clause uses -/

/-- `Der μ cl Q t e`: the test `e` is derived at the root of `t`, and every use of a clause
`c` for a named flag `n` at a node `x` satisfies `Q n c x`. -/
inductive Der (μ : Mode) (cl : α → List (Clause α)) (Q : α → Clause α → Tm → Prop) :
    Tm → Ex α → Prop
  | u {t : Tm} : uf μ t = true → Der μ cl Q t .u
  | v {t : Tm} : vf μ t = true → Der μ cl Q t .v
  | flag {t : Tm} {n : α} {c : Clause α} : c ∈ cl n → Q n c t → Der μ cl Q t c.toEx →
      Der μ cl Q t (.flag n)
  | F {l r : Tm} {p q : Ex α} : label (l ⬝ r) = .F → Der μ cl Q l p → Der μ cl Q r q →
      Der μ cl Q (l ⬝ r) (.F p q)
  | R {l r : Tm} {p : Ex α} : label (l ⬝ r) = .R → Der μ cl Q r p → Der μ cl Q (l ⬝ r) (.R p)
  | L {l r : Tm} {p : Ex α} : label (l ⬝ r) = .L → Der μ cl Q l p → Der μ cl Q (l ⬝ r) (.L p)
  | orL {t : Tm} {p q : Ex α} : Der μ cl Q t p → Der μ cl Q t (.or p q)
  | orR {t : Tm} {p q : Ex α} : Der μ cl Q t q → Der μ cl Q t (.or p q)

namespace Der
variable {Q : α → Clause α → Tm → Prop} {t l r : Tm} {p q e : Ex α} {n : α}

/-- A derived test holds. -/
theorem to_holds (h : Der μ cl Q t e) : holds μ cl t e = true := by
  induction h with
  | u h => rw [holds_u]; exact h
  | v h => rw [holds_v]; exact h
  | flag hc _ _ ih => exact holds_flag.mpr ⟨_, hc, ih⟩
  | F hl _ _ ih1 ih2 => exact holds_F_app.mpr ⟨hl, ih1, ih2⟩
  | R hl _ ih => exact holds_R_app.mpr ⟨hl, ih⟩
  | L hl _ ih => exact holds_L_app.mpr ⟨hl, ih⟩
  | orL _ ih => exact holds_or.mpr (.inl ih)
  | orR _ ih => exact holds_or.mpr (.inr ih)

theorem F_app (h : Der μ cl Q (l ⬝ r) (.F p q)) :
    label (l ⬝ r) = .F ∧ Der μ cl Q l p ∧ Der μ cl Q r q := by
  cases h with
  | F hl h1 h2 => exact ⟨hl, h1, h2⟩

theorem R_app (h : Der μ cl Q (l ⬝ r) (.R p)) : label (l ⬝ r) = .R ∧ Der μ cl Q r p := by
  cases h with
  | R hl h1 => exact ⟨hl, h1⟩

theorem L_app (h : Der μ cl Q (l ⬝ r) (.L p)) : label (l ⬝ r) = .L ∧ Der μ cl Q l p := by
  cases h with
  | L hl h1 => exact ⟨hl, h1⟩

theorem F_label (h : Der μ cl Q t (.F p q)) : label t = .F := holds_F_label h.to_holds

theorem R_label (h : Der μ cl Q t (.R p)) : label t = .R := holds_R_label h.to_holds

theorem L_label (h : Der μ cl Q t (.L p)) : label t = .L := holds_L_label h.to_holds

theorem or_inv (h : Der μ cl Q t (.or p q)) : Der μ cl Q t p ∨ Der μ cl Q t q := by
  cases h with
  | orL h => exact .inl h
  | orR h => exact .inr h

theorem flag_inv (h : Der μ cl Q t (.flag n)) :
    ∃ c, c ∈ cl n ∧ Q n c t ∧ Der μ cl Q t c.toEx := by
  cases h with
  | flag hc hq h => exact ⟨_, hc, hq, h⟩

theorem u_inv (h : Der μ cl Q t .u) : uf μ t = true := by
  cases h with
  | u h => exact h

theorem v_inv (h : Der μ cl Q t .v) : vf μ t = true := by
  cases h with
  | v h => exact h

end Der

/-! ### Tests without named flags -/

/-- The test contains no named flag. -/
def Ex.flagFree : Ex α → Bool
  | .u => true
  | .v => true
  | .flag _ => false
  | .F p q => p.flagFree && q.flagFree
  | .R p => p.flagFree
  | .L p => p.flagFree
  | .or p q => p.flagFree && q.flagFree

/-- A test without named flags that holds is derived, whatever is recorded. -/
theorem der_of_holds {Q : α → Clause α → Tm → Prop} {e : Ex α} : ∀ {t : Tm},
    e.flagFree = true → holds μ cl t e = true → Der μ cl Q t e := by
  induction e with
  | u => intro t _ h; rw [holds_u] at h; exact .u h
  | v => intro t _ h; rw [holds_v] at h; exact .v h
  | flag n => intro t hf _; simp [Ex.flagFree] at hf
  | F p q ihp ihq =>
    intro t hf h
    simp only [Ex.flagFree, Bool.and_eq_true] at hf
    obtain ⟨l, r, rfl, hlab, h1, h2⟩ := holds_F.mp h
    exact .F hlab (ihp hf.1 h1) (ihq hf.2 h2)
  | R p ih =>
    intro t hf h
    obtain ⟨l, r, rfl, hlab, h1⟩ := holds_R.mp h
    exact .R hlab (ih hf h1)
  | L p ih =>
    intro t hf h
    obtain ⟨l, r, rfl, hlab, h1⟩ := holds_L.mp h
    exact .L hlab (ih hf h1)
  | or p q ihp ihq =>
    intro t hf h
    simp only [Ex.flagFree, Bool.and_eq_true] at hf
    rcases holds_or.mp h with h1 | h1
    · exact .orL (ihp hf.1 h1)
    · exact .orR (ihq hf.2 h1)

/-! ### The top-down walk -/

/-- One node of the walk, given the flags `hl`, `hr` and the walks `wl`, `wr` of the two
children.  At a named flag `n`: the first clause that holds; the result is the end of the walk
below that clause, or `(n, t)` itself if the walk does not continue. -/
def Ex.walkNode (μ : Mode) (cl : α → List (Clause α)) (t : Tm) (lab : Label)
    (hl hr : Ex α → Bool) (wl wr : Ex α → Option (α × Tm)) : Ex α → Option (α × Tm)
  | .u => none
  | .v => none
  | .flag n => (cl n).findSome? fun c =>
      match c with
      | .F p q =>
        if lab == .F && hr q && hl p then some (((wl p).or (wr q)).getD (n, t)) else none
      | .R p => if lab == .R && hr p then some ((wr p).getD (n, t)) else none
      | .L p => if lab == .L && hl p then some ((wl p).getD (n, t)) else none
  | .F p q => (wl p).or (wr q)
  | .R p => wr p
  | .L p => wl p
  | .or p q =>
    if Ex.evalNode μ cl t lab hl hr p then walkNode μ cl t lab hl hr wl wr p
    else walkNode μ cl t lab hl hr wl wr q

/-- The walk from the node `t` with the test `e`: the last named flag on the path of first
successful alternatives, with the node where it was evaluated. -/
def walk (μ : Mode) (cl : α → List (Clause α)) : Tm → Ex α → Option (α × Tm)
  | S => Ex.walkNode μ cl S .dash (fun _ => false) (fun _ => false) (fun _ => none)
      (fun _ => none)
  | app l r => Ex.walkNode μ cl (l ⬝ r) (label (l ⬝ r)) (holds μ cl l) (holds μ cl r)
      (walk μ cl l) (walk μ cl r)

section walkLemmas
variable {t l r : Tm} {p q : Ex α} {n : α}

theorem walk_u (t : Tm) : walk μ cl t .u = none := by cases t <;> rfl

theorem walk_v (t : Tm) : walk μ cl t .v = none := by cases t <;> rfl

theorem walk_F_app : walk μ cl (l ⬝ r) (.F p q) = (walk μ cl l p).or (walk μ cl r q) := rfl

theorem walk_R_app : walk μ cl (l ⬝ r) (.R p) = walk μ cl r p := rfl

theorem walk_L_app : walk μ cl (l ⬝ r) (.L p) = walk μ cl l p := rfl

theorem walk_or (t : Tm) (p q : Ex α) : walk μ cl t (.or p q) =
    if holds μ cl t p = true then walk μ cl t p else walk μ cl t q := by
  cases t <;> rfl

/-- At a named flag: the first clause that holds, and the end of the walk below it. -/
theorem walk_flag (t : Tm) (n : α) : walk μ cl t (.flag n) =
    (cl n).findSome? fun c =>
      if holds μ cl t c.toEx = true then some ((walk μ cl t c.toEx).getD (n, t)) else none := by
  cases t with
  | S =>
    show (cl n).findSome? _ = (cl n).findSome? _
    congr 1
    funext c
    cases c <;> rfl
  | app l r =>
    show (cl n).findSome? _ = (cl n).findSome? _
    congr 1
    funext c
    cases c <;> rfl

end walkLemmas

theorem findSome_of_mem {β γ : Type} {f : β → Option γ} : ∀ {l : List β} {c : β}, c ∈ l →
    (f c).isSome = true → ∃ r, l.findSome? f = some r
  | [], _, hc, _ => by cases hc
  | a :: l, c, hc, h => by
    cases hfa : f a with
    | some r => exact ⟨r, by simp [List.findSome?, hfa]⟩
    | none =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [hfa] at h
        cases h
      · obtain ⟨r, hr⟩ := findSome_of_mem hc' h
        exact ⟨r, by simp [List.findSome?, hfa, hr]⟩

theorem mem_of_findSome {β γ : Type} {f : β → Option γ} {r : γ} : ∀ {l : List β},
    l.findSome? f = some r → ∃ c, c ∈ l ∧ f c = some r
  | [], h => by simp at h
  | a :: l, h => by
    cases hfa : f a with
    | some r' =>
      simp only [List.findSome?, hfa] at h
      exact ⟨a, .head _, by rw [hfa, h]⟩
    | none =>
      simp only [List.findSome?, hfa] at h
      obtain ⟨c, hc, hfc⟩ := mem_of_findSome h
      exact ⟨c, .tail _ hc, hfc⟩

/-- The walk from a named flag succeeds exactly if the flag holds. -/
theorem holds_of_walk_flag {t : Tm} {n : α} {r : α × Tm}
    (h : walk μ cl t (.flag n) = some r) : holds μ cl t (.flag n) = true := by
  rw [walk_flag] at h
  obtain ⟨c, hc, hf⟩ := mem_of_findSome h
  split at hf
  · next hh => exact holds_flag.mpr ⟨c, hc, hh⟩
  · cases hf

theorem walk_flag_some {t : Tm} {n : α} (h : holds μ cl t (.flag n) = true) :
    ∃ r, walk μ cl t (.flag n) = some r := by
  obtain ⟨c, hc, hh⟩ := holds_flag.mp h
  rw [walk_flag]
  exact findSome_of_mem hc (by simp [hh])

/-- A test without named flags is not walked. -/
theorem walk_flagFree {e : Ex α} : ∀ (t : Tm), e.flagFree = true → walk μ cl t e = none := by
  induction e with
  | u => intro t _; exact walk_u t
  | v => intro t _; exact walk_v t
  | flag n => intro t h; simp [Ex.flagFree] at h
  | F p q ihp ihq =>
    intro t h
    simp only [Ex.flagFree, Bool.and_eq_true] at h
    cases t with
    | S => rfl
    | app l r =>
      rw [walk_F_app, ihp l h.1, ihq r h.2]
      rfl
  | R p ih =>
    intro t h
    cases t with
    | S => rfl
    | app l r =>
      rw [walk_R_app]
      exact ih r h
  | L p ih =>
    intro t h
    cases t with
    | S => rfl
    | app l r =>
      rw [walk_L_app]
      exact ih l h
  | or p q ihp ihq =>
    intro t h
    simp only [Ex.flagFree, Bool.and_eq_true] at h
    rw [walk_or]
    split
    · exact ihp t h.1
    · exact ihq t h.2

/-! ### Tests that describe one path -/

/-- The test describes one path: at every fork at most one side contains a named flag, and the
two sides of a disjunction agree on containing one. -/
def Ex.pathy : Ex α → Bool
  | .u => true
  | .v => true
  | .flag _ => true
  | .F p q => (p.flagFree || q.flagFree) && p.pathy && q.pathy
  | .R p => p.pathy
  | .L p => p.pathy
  | .or p q => p.pathy && q.pathy && (p.flagFree == q.flagFree)

/-- A successful one-path test that contains a named flag is walked to an end. -/
theorem walk_some {e : Ex α} : ∀ (t : Tm), e.pathy = true → e.flagFree = false →
    holds μ cl t e = true → ∃ r, walk μ cl t e = some r := by
  induction e with
  | u => intro t _ h; simp [Ex.flagFree] at h
  | v => intro t _ h; simp [Ex.flagFree] at h
  | flag n => intro t _ _ h; exact walk_flag_some h
  | F p q ihp ihq =>
    intro t hp hf h
    obtain ⟨l, r, rfl, _, h1, h2⟩ := holds_F.mp h
    simp only [Ex.pathy, Bool.and_eq_true, Bool.or_eq_true] at hp
    simp only [Ex.flagFree] at hf
    rw [walk_F_app]
    cases hpf : p.flagFree with
    | false =>
      obtain ⟨x, hx⟩ := ihp l hp.1.2 hpf h1
      exact ⟨x, by rw [hx]; rfl⟩
    | true =>
      have hqf : q.flagFree = false := by
        rw [hpf] at hf
        simpa using hf
      obtain ⟨x, hx⟩ := ihq r hp.2 hqf h2
      exact ⟨x, by rw [walk_flagFree l hpf, hx]; rfl⟩
  | R p ih =>
    intro t hp hf h
    obtain ⟨l, r, rfl, _, h1⟩ := holds_R.mp h
    rw [walk_R_app]
    exact ih r hp hf h1
  | L p ih =>
    intro t hp hf h
    obtain ⟨l, r, rfl, _, h1⟩ := holds_L.mp h
    rw [walk_L_app]
    exact ih l hp hf h1
  | or p q ihp ihq =>
    intro t hp hf h
    simp only [Ex.pathy, Bool.and_eq_true, beq_iff_eq] at hp
    simp only [Ex.flagFree] at hf
    obtain ⟨⟨hp1, hp2⟩, heq⟩ := hp
    have hpq : p.flagFree = false ∧ q.flagFree = false := by
      revert hf heq
      cases p.flagFree <;> cases q.flagFree <;> simp
    rw [walk_or]
    split
    · next hh => exact ihp t hp1 hpq.1 hh
    · next hh =>
      rcases holds_or.mp h with h1 | h2
      · exact absurd h1 hh
      · exact ihq t hp2 hpq.2 h2

/-- The fact recorded along the walk that ends at `r`: a clause without named flags is used
only at the end `r`. -/
def EndsAt (r : α × Tm) : α → Clause α → Tm → Prop :=
  fun n c x => c.toEx.flagFree = true → (n, x) = r

private theorem walk_der_node (hcl : ∀ n c, c ∈ cl n → c.toEx.pathy = true) (t : Tm)
    (hform : ∀ (c : Clause α), c.toEx.pathy = true → holds μ cl t c.toEx = true →
      ∀ r, walk μ cl t c.toEx = some r → Der μ cl (EndsAt r) t c.toEx) :
    ∀ (e : Ex α), e.pathy = true → holds μ cl t e = true → ∀ r, walk μ cl t e = some r →
      Der μ cl (EndsAt r) t e := by
  intro e
  induction e with
  | u => intro _ _ r h; rw [walk_u] at h; cases h
  | v => intro _ _ r h; rw [walk_v] at h; cases h
  | flag n =>
    intro _ _ r h
    rw [walk_flag] at h
    obtain ⟨c, hc, hf⟩ := mem_of_findSome h
    split at hf
    · next hh =>
      cases hw : walk μ cl t c.toEx with
      | some r' =>
        rw [hw] at hf
        have e1 : r' = r := by simpa using hf
        subst e1
        refine .flag hc ?_ (hform c (hcl n c hc) hh r' hw)
        intro hff
        rw [walk_flagFree t hff] at hw
        cases hw
      | none =>
        rw [hw] at hf
        have e1 : (n, t) = r := by simpa using hf
        have hff : c.toEx.flagFree = true := by
          cases h' : c.toEx.flagFree with
          | true => rfl
          | false =>
            obtain ⟨x, hx⟩ := walk_some t (hcl n c hc) h' hh
            rw [hw] at hx
            cases hx
        exact .flag hc (fun _ => e1) (der_of_holds hff hh)
    · cases hf
  | F p q _ _ => intro hp hh r h; exact hform (.F p q) hp hh r h
  | R p _ => intro hp hh r h; exact hform (.R p) hp hh r h
  | L p _ => intro hp hh r h; exact hform (.L p) hp hh r h
  | or p q ihp ihq =>
    intro hp hh r h
    simp only [Ex.pathy, Bool.and_eq_true] at hp
    rw [walk_or] at h
    split at h
    · next h1 => exact .orL (ihp hp.1.1 h1 r h)
    · next h1 =>
      rcases holds_or.mp hh with h2 | h2
      · exact absurd h2 h1
      · exact .orR (ihq hp.1.2 h2 r h)

/-- **The walk is a successful path.**  If every clause describes one path, then a walk that
ends at `r` is a derivation in which a clause without named flags is used only at `r`. -/
theorem walk_der (hcl : ∀ n c, c ∈ cl n → c.toEx.pathy = true) : ∀ (t : Tm) (e : Ex α),
    e.pathy = true → holds μ cl t e = true → ∀ r, walk μ cl t e = some r →
    Der μ cl (EndsAt r) t e := by
  intro t
  induction t with
  | S =>
    refine walk_der_node hcl S ?_
    intro c _ hh
    cases c <;> simp [Clause.toEx, holds, Ex.evalNode] at hh
  | app l r ihl ihr =>
    refine walk_der_node hcl (l ⬝ r) ?_
    intro c hp hh x hw
    cases c with
    | F p q =>
      obtain ⟨hlab, h1, h2⟩ := holds_F_app.mp hh
      simp only [Clause.toEx, Ex.pathy, Bool.and_eq_true, Bool.or_eq_true] at hp
      have hw' : (walk μ cl l p).or (walk μ cl r q) = some x := hw
      cases hwl : walk μ cl l p with
      | some x' =>
        rw [hwl] at hw'
        have e1 : x' = x := by simpa using hw'
        subst e1
        have hpf : p.flagFree = false := by
          cases h' : p.flagFree with
          | false => rfl
          | true =>
            rw [walk_flagFree l h'] at hwl
            cases hwl
        have hqf : q.flagFree = true := by
          rcases hp.1.1 with h' | h'
          · rw [hpf] at h'
            cases h'
          · exact h'
        exact .F hlab (ihl p hp.1.2 h1 x' hwl) (der_of_holds hqf h2)
      | none =>
        rw [hwl] at hw'
        have hw'' : walk μ cl r q = some x := hw'
        have hqf : q.flagFree = false := by
          cases h' : q.flagFree with
          | false => rfl
          | true =>
            rw [walk_flagFree r h'] at hw''
            cases hw''
        have hpf : p.flagFree = true := by
          rcases hp.1.1 with h' | h'
          · exact h'
          · rw [hqf] at h'
            cases h'
        exact .F hlab (der_of_holds hpf h1) (ihr q hp.2 h2 x hw'')
    | R p =>
      obtain ⟨hlab, h1⟩ := holds_R_app.mp hh
      exact .R hlab (ihr p hp h1 x hw)
    | L p =>
      obtain ⟨hlab, h1⟩ := holds_L_app.mp hh
      exact .L hlab (ihl p hp h1 x hw)

end STape
