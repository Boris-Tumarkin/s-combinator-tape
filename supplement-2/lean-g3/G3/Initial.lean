import G3.Launch

/-! The only unguarded occurrence of the distinguished bracket in the
initial syntax is the right operand of the final negative. -/
namespace G3.Supply
open STape STape.Tm

variable {l r t u x y : Tm} {A E : Word} {ys : List Word}

private structure Parents (t : Tm) : Prop where
  onRight : ∀ l, Inside (l ⬝ br B) t → l = br G
  onLeft : ∀ r, ¬ Inside (br B ⬝ r) t

private structure Good (t : Tm) : Prop extends Parents t where
  neB : t ≠ B
  neBr : t ≠ br B

private theorem insideApp (h : Inside t (l ⬝ r)) : t = l ⬝ r ∨ Inside t l ∨ Inside t r := by
  cases h with
  | here => exact .inl rfl
  | left _ h => exact .inr (.inl h)
  | right _ h => exact .inr (.inr h)

private theorem Parents.app (hl : Parents l) (hr : Parents r)
    (e : l ≠ br B) (k : r = br B → l = br G) : Parents (l ⬝ r) := by
  constructor
  · intro x hx
    rcases insideApp hx with eq | a | b
    · obtain ⟨p,q⟩ := Tm.app.inj eq
      exact p.trans (k q.symm)
    · exact hl.onRight _ a
    · exact hr.onRight _ b
  · intro y hy
    rcases insideApp hy with eq | a | b
    · exact e (Tm.app.inj eq).1.symm
    · exact hl.onLeft _ a
    · exact hr.onLeft _ b

private theorem Good.app (hl : Good l) (hr : Good r) (e : l ⬝ r ≠ B) : Good (l ⬝ r) :=
  ⟨hl.toParents.app hr.toParents hl.neBr (fun h => (hr.neBr h).elim),
    e,fun h => hr.neB (Tm.app.inj h).2⟩

private theorem gS : Good S := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro h; cases h
  · intro h; cases h

private theorem Good.bracket (h : Good t) : Good (br t) :=
  gS.app h (by intro e; cases e)

private theorem Good.both (h : Good x) (k : Good y) (e : pair x y ≠ B) :
    Good (pair x y) := h.bracket.app k e

private theorem gM (h : Good x) (k : Good y) : Good (M x y) :=
  h.bracket.both k.bracket (by intro e; cases e)

private theorem gE (h : Good x) : Good (G3.E x) :=
  h.bracket.both gS (by intro e; cases e)

private theorem gG : Good G := gM gS gS
private theorem gO : Good O := gE (gM gG gG)

private theorem gTower (n : Nat) : Good (tower n) := by
  induction n with
  | zero => exact gS
  | succ _ ih => exact ih.bracket

private theorem tower_leaves (n : Nat) : (tower n).leaves = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tower,br,leaves,ih]; omega

private theorem gTag {i : Nat} (h : i ≠ 9) : Good (tag i) := by
  apply gO.both (gTower i)
  intro e
  have h' : tower i = tower 9 := (Tm.app.inj e).2
  have eq := congrArg Tm.leaves h'
  rw [tower_leaves,tower_leaves] at eq
  omega

private theorem gNeg (h : Good t) : Good (neg t) :=
  gG.both h.bracket (by intro e; cases e)

/-- The one exceptional bracket comes from the final negative over B. -/
private theorem gFinal : Good (neg B) := by
  have pb : Parents B := gO.bracket.toParents.app (gTower 9).toParents gO.bracket.neBr
    (fun h => ((gTower 9).neBr h).elim)
  have p : Parents (br B) := gS.toParents.app pb gS.neBr (by intro h; cases h)
  refine ⟨gG.bracket.toParents.app p gG.bracket.neBr (fun _ => rfl),?_,?_⟩
  · intro e; cases e
  · intro e; cases e

private theorem gActor {j : Option Nat} (h : j ≠ some 9) : Good (actor j) := by
  cases j with
  | none => exact gO
  | some i => exact gTag (fun e => h (congrArg some e))

private theorem gWrite (h : Sign.plus (some 9) ∉ E) (nx : Good x) : Good (write E x) := by
  induction E with
  | nil => exact nx
  | cons s Y ih =>
    have tail := ih (fun k => h (List.mem_cons_of_mem s k))
    cases s with
    | minus => exact gNeg tail
    | plus j =>
      rw [write_plus,pos_eq]
      exact gM (gActor (fun e => h (by rw [e]; exact List.mem_cons_self ..))) tail

private theorem gTerminal (h : Sign.plus (some 9) ∉ E) : Good (terminal (E ++ [Sign.minus])) := by
  unfold terminal
  rw [write_append]
  exact gM gO (gNeg (gWrite h gFinal))

private def AllGood (cs : List Tm) := ∀ t ∈ cs, Good t

private theorem gCodes (h : Sign.plus (some 9) ∉ A) : AllGood (codes A) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  cases s with
  | minus => exact gG
  | plus j => exact (gActor (j := j) (fun e => h (e ▸ hs))).bracket

private theorem gBuild {cs : List Tm} (h : AllGood cs) : Good (Build cs) ∧ IsPair (Build cs) := by
  suffices ∀ t, Good t → IsPair t → Good (cs.foldl Push t) ∧ IsPair (cs.foldl Push t) from
    this G gG ⟨_,_,rfl⟩
  induction cs with
  | nil => exact fun _ ht hp => ⟨ht,hp⟩
  | cons u cs ih =>
    intro t ht _
    exact ih (fun _ e => h _ (List.mem_cons_of_mem u e)) _
      (gE (gM ht (h u (List.mem_cons_self ..)))) ⟨_,_,rfl⟩

private theorem gWriter (d : Nat) (h : Sign.plus (some 9) ∉ A) : Good (writer d A) := by
  apply (gBuild (cs := writerCode d A) ?_).1
  intro t ht
  rcases List.mem_append.mp ht with hm | hm
  · rw [(List.mem_replicate.mp hm).2]; exact gO.bracket
  rcases List.mem_cons.mp hm with rfl | hh
  · exact gG
  · exact gCodes h t hh

private theorem pair_neB (h : IsPair y) : pair x y ≠ B := by
  obtain ⟨a,b,rfl⟩ := h
  intro e
  cases e

private theorem gMenu (d : Nat) (hy : ∀ Y ∈ ys, Sign.plus (some 9) ∉ Y)
    (ha : Sign.plus (some 9) ∉ A) : Good (menu d ys A) ∧ IsPair (menu d ys A) := by
  induction ys with
  | nil => exact gBuild (gCodes ha)
  | cons Y ys ih =>
    obtain ⟨hg,hp⟩ := ih (fun _ e => hy _ (List.mem_cons_of_mem _ e))
    exact ⟨(gWriter d (hy Y (List.mem_cons_self ..))).both hg (pair_neB hp),⟨_,_,rfl⟩⟩

private theorem gH (d : Nat) (h : Good x) : Good (H d x) := by
  have k : AllGood (reserveCode d x) := by
    intro t ht
    rcases List.mem_append.mp ht with hm | hm
    · rw [(List.mem_replicate.mp hm).2]; exact gO.bracket
    rcases List.mem_cons.mp hm with rfl | hh
    · exact gG
    rcases List.mem_cons.mp hh with rfl | hr
    · exact h.bracket
    rw [(List.mem_replicate.mp hr).2]
    exact gG
  exact gM (gBuild k).1 (gTag (by decide))

theorem initial_syntax (d : Nat) (hy : ∀ Y ∈ ys, Sign.plus (some 9) ∉ Y)
    (ha : Sign.plus (some 9) ∉ A) (he : Sign.plus (some 9) ∉ E) :
    (∀ l, Inside (l ⬝ br B) (start d ys A E) → l = br G) ∧
    (∀ w, ¬ Inside (pair B (br w)) (start d ys A E)) := by
  have ht := gTerminal he
  have hr := gO.both ht (pair_neB ⟨_,_,rfl⟩)
  have hb := (gH d (gMenu d hy ha).1).both hr (pair_neB ⟨_,_,rfl⟩)
  have hs : Good (start d ys A E) := gG.app hb (by intro e; cases e)
  exact ⟨hs.onRight,fun w => hs.onLeft (br w)⟩

theorem initial_size (d : Nat) (ys : List Word) (A E : Word) :
    (br B).leaves < (base d (menu d ys A) (E ++ [Sign.minus])).leaves := by
  have bound : ∀ Y : Word, B.leaves ≤ (write Y B).leaves := by
    intro Y
    induction Y with
    | nil => exact Nat.le_refl _
    | cons s Y ih =>
      change _ ≤ (pair (instr s) (br (write Y B))).leaves
      simp only [pair,br,leaves]
      omega
  have h := bound (E ++ [Sign.minus])
  change (br B).leaves < (pair (H d (menu d ys A)) (pair O
    (M O (neg (write (E ++ [Sign.minus]) B))))).leaves
  simp only [M,neg,pair,br,leaves]
  omega

end G3.Supply
