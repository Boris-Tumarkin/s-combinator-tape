import G3.ExactWalk

/-!
# Realizing the prescribed output of one accepted spelling

The chosen chain has literal delivery wrappers. Track the tail of
each positive on this chain, so the final opening uses exactly the
specified positive and the resulting walk reads its complete suffix.
-/
namespace G3.WithTail
open STape STape.Tm Supply

variable {d i : Nat} {x y f z u v t : Tm} {a b w tail E : Word} {ys : List Word}

/-- A path through fields, with an equation about the actual tail of
each available positive. A later reduction may choose the same path
several times. -/
private inductive Guided : Tm → Word → Prop
  | last {x : Tm} : Field (neg B) x → Guided x [.minus]
  | minus {x t : Tm} {w : Word} :
      Field (neg t) x → Guided t w → Guided x (.minus :: w)
  | plus {x t : Tm} {j : Option Nat} {w : Word} :
      Field (pos j t) x → walk t = w.map bit → Guided t w → Guided x (.plus j :: w)

private theorem Guided.up (h : Guided x w) (e : Field x y) : Guided y w := by
  cases h with
  | last r => exact .last (r.trans e)
  | minus r s => exact .minus (r.trans e) s
  | plus r h s => exact .plus (r.trans e) h s

private theorem Guided.active (h : Guided x w) : Active x := by
  cases h with
  | last r => exact .minus r
  | minus r _ => exact .minus r
  | plus r _ _ => exact .plus r

private theorem Guided.popN (h : Guided x (.minus :: w)) (ne : w ≠ []) :
    ∃ t, Field (neg t) x ∧ Guided t w := by
  cases h with
  | last => contradiction
  | minus r s => exact ⟨_,r,s⟩

private theorem Guided.popP {j : Option Nat} (h : Guided x (.plus j :: w)) :
    ∃ t, Field (pos j t) x ∧ walk t = w.map bit ∧ Guided t w := by
  cases h with
  | plus r h s => exact ⟨_,r,h,s⟩

private structure Track (x : Tm) (w : Word) : Prop where
  guide : Guided x w
  eq : walk x = w.map bit
  shape : ∃ l r, x = pair l r
  ne : x ≠ G

private theorem Track.write (h : Track x w) (a : Word) :
    Track (Supply.write a x) (a ++ w) := by
  induction a with
  | nil => exact h
  | cons s a ih =>
    cases s with
    | minus =>
      rw [write_minus,List.cons_append]
      exact ⟨.minus .self ih.guide,
        congrArg (List.cons false) ih.eq,⟨_,_,rfl⟩,by intro e; cases e⟩
    | plus j =>
      rw [write_plus,List.cons_append]
      exact ⟨.plus .self ih.eq ih.guide,
        congrArg (List.cons true) ih.eq,⟨_,_,rfl⟩,by intro e; cases j <;> cases e⟩

private theorem Track.wrap (h : Track x w) (d : Nat) (z v : Tm) :
    Track (delivery d z x v) w := by
  have ne : delivery d z x v ≠ G := by
    intro e
    have z : pair x (br v) = br S := (Tm.app.inj e).2
    cases z
  refine ⟨h.guide.up (.right _ (.left _ .self)),?_,⟨_,_,rfl⟩,ne⟩
  suffices walk (pair x (br v)) = walk x from this.trans h.eq
  obtain ⟨l,r,e⟩ := h.shape
  subst x
  change (visit (S ⬝ pair l r ⬝ (S ⬝ v))).1 = (visit (pair l r)).1
  rw [visit.eq_1,ite_eq_right h.ne]
  rfl

private theorem chain_track (h : Chain d (E ++ [.minus]) ys x) :
    Track x (ys.flatten ++ (E ++ [.minus])) := by
  induction h with
  | nil =>
    have last : Track (neg B) [.minus] :=
      ⟨.last .self,rfl,⟨_,_,rfl⟩,by intro e; cases e⟩
    rw [write_append]
    exact (last.write E).wrap _ _ _
  | cons _ ih =>
    rw [List.flatten_cons,List.append_assoc]
    exact (ih.write _).wrap _ _ _

private def Seen (i : Nat) (tail : Word) (x : Tm) : Prop :=
  ∃ u v, Route x (event i u v) ∧ walk u = tail.map bit

private theorem Seen.back (s : Route x y) (h : Seen i tail y) : Seen i tail x := by
  obtain ⟨u,v,h,e⟩ := h
  exact ⟨u,v,s.trans h,e⟩

/-- Follow an arbitrary reading, preserving the left suffix at each
choice. Only the negative endpoint of the right path is needed. -/
private theorem witnessed {A D : Reading.Word} (r : Reading.Reads A D)
    (ha : a.map bit = A) (hb : b.map bit = D)
    (l : Guided x (a ++ .plus (some i) :: tail))
    (k : Spells y (b ++ [.minus])) (acc : Access f z x y) :
    Seen i tail (f ⬝ z) := by
  induction r generalizing a b x y f z with
  | nil =>
    simp at ha hb
    subst a b
    obtain ⟨_,e,eq,_⟩ := Guided.popP l
    obtain ⟨v,_,s⟩ := pay (((acc.choose e).swap.choose k.stop).swap)
    exact ⟨_,v,s,eq⟩
  | left r ih =>
    cases a with
    | nil => contradiction
    | cons s a =>
      cases s with
      | minus => simp [bit] at ha
      | plus =>
        obtain ⟨_,e,_,h⟩ := Guided.popP l
        obtain ⟨_,_,s,fresh⟩ := peel (acc.choose e)
        exact Seen.back s (ih (List.cons.inj ha).2 hb h k fresh)
  | right r ih =>
    cases b with
    | nil => contradiction
    | cons s b =>
      cases s with
      | minus => simp [bit] at hb
      | plus =>
        obtain ⟨_,e,h⟩ := Spells.popP k
        obtain ⟨_,_,s,fresh⟩ := peel (acc.swap.choose e)
        exact Seen.back s (ih ha (List.cons.inj hb).2 l h fresh.swap)
  | pair s _ ih =>
    cases a with
    | nil => contradiction
    | cons va a =>
      cases b with
      | nil => contradiction
      | cons vb b =>
        have ea := (List.cons.inj ha).2
        have eb := (List.cons.inj hb).2
        cases s <;> cases va <;> cases vb <;> simp [bit] at ha hb
        · obtain ⟨_,e,h⟩ := Guided.popN l (by simp)
          obtain ⟨_,g,j⟩ := Spells.popP k
          obtain ⟨_,_,s,fresh⟩ := advance ((acc.choose e).swap.choose g) h.active
          exact Seen.back s (ih ea eb h j fresh.swap)
        · obtain ⟨_,e,_,h⟩ := Guided.popP l
          obtain ⟨_,g,j⟩ := Spells.popN k (by simp)
          obtain ⟨_,_,s,fresh⟩ := advance (((acc.choose e).swap.choose g).swap) j.active
          exact Seen.back s (ih ea eb h j fresh)

variable {P : Packets.Program}

theorem positive (mem : ∀ Y ∈ ys, Y ∈ P.config.ys)
    (ha : P.launch ++ (ys.flatten ++ (P.endWord ++ [.minus])) = a ++ .plus (some i) :: tail)
    (hb : P.launch ++ (ys.flatten ++ (P.endWord ++ [.minus])) = b ++ [.minus])
    (r : Reading.Reads (a.map bit) (b.map bit)) :
    ∃ t u v, IRed P.term t ∧ Inside (event i u v) t ∧ walk u = tail.map bit := by
  have d : 0 < P.d := by unfold Packets.Program.d; omega
  obtain ⟨x,chain,nx,route⟩ := supply d P.config.nonempty (P.endWord ++ [.minus]) ys mem
  have access : Access (pair S (write P.launch x)) (pair S (write P.launch x))
      (write P.launch x) (write P.launch x) :=
    ⟨.two .leaf (nWrite _ nx),.two .leaf (nWrite _ nx),.right _ .self,.right _ .self,
      .right _ .self,.right _ .self⟩
  have left := ((chain_track chain).write P.launch).guide
  have right := chain.spells.prepend P.launch
  rw [ha] at left
  rw [hb] at right
  have s := witnessed r rfl rfl left right access
  have g := Seen.back (Route.ofRed (reflectG (nWrite P.launch nx))) s
  obtain ⟨u,v,⟨t,f,e⟩,eq⟩ := Seen.back route g
  exact ⟨t,u,v,f,e,eq⟩

private theorem exact_inside {e : Tm} (h : Enabled (fun m => m = e) t) : Inside e t := by
  refine Enabled.induction (motive := Inside e) ?_ ?_ ?_ h
  · rintro _ _ _ _ _ _ rfl
    exact .here
  · exact fun {_ r} k => .left r k
  · exact fun {l _} k => .right l k

/-- Both holes are fixed before the schedule is selected. -/
theorem same_event (red : IRed P.term t) (hit : Inside (event i u v) t) :
    (∃ k, Inside (event i u v) (ticks k P.term)) ∧
    (∀ r : IRun, r.tree 0 = P.term → r.Fair → ∃ k, Inside (event i u v) (r.tree k)) := by
  have s := (safe_history nG
    (nBase P.d (nMenu P.d P.config.ys P.launch) (P.endWord ++ [Sign.minus])) red).cut hit
  have en : Enabled (fun m => m = event i u v) t :=
    hit.enabled ⟨[],_,event_enabled i s.parts.1.parts.2.bracket s.parts.2.parts.2.bracket,rfl⟩
  constructor
  · obtain ⟨k,h⟩ := enabled_ticks red en
    exact ⟨k,exact_inside h⟩
  · intro r start fair
    rw [← start] at red
    obtain ⟨k,h⟩ := enabled_fair r fair red en
    exact ⟨k,exact_inside h⟩

theorem positive_schedules (mem : ∀ Y ∈ ys, Y ∈ P.config.ys)
    (ha : P.launch ++ (ys.flatten ++ (P.endWord ++ [.minus])) = a ++ .plus (some i) :: tail)
    (hb : P.launch ++ (ys.flatten ++ (P.endWord ++ [.minus])) = b ++ [.minus])
    (r : Reading.Reads (a.map bit) (b.map bit)) :
    ∃ u v, walk u = tail.map bit ∧
      (∃ t, IRed P.term t ∧ Inside (event i u v) t) ∧
      (∃ k, Inside (event i u v) (ticks k P.term)) ∧
      (∀ run : IRun, run.tree 0 = P.term → run.Fair → ∃ k, Inside (event i u v) (run.tree k)) := by
  obtain ⟨t,u,v,red,hit,eq⟩ := positive mem ha hb r
  exact ⟨u,v,eq,⟨t,red,hit⟩,same_event red hit⟩

end G3.WithTail
