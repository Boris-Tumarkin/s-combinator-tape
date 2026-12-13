import G3.LaunchCatalog

/-! Read the first two headers, preserving the endpoint of each reader. -/
namespace G3.Encoding
open Supply Lineage
open Packets (front Program)
open Reading (run P N preA preB)
open Vertical (Label slotsA slotsB color)
open Orbit (Machine Config)
open PacketRows (Token Packet launch firstD)
open RowWord
variable {m n i : Nat} {M : Machine m n} {input : Config m n}
  {x y : Reading.Word} {v t : Word} {s : Bool}

private theorem initial_mark {a : Token m n} (h : a.kind = .I) : a.A.datum.marked = none := by
  cases e : a.shape <;> simp [Token.A,Token.datum,h,e]

private theorem pair_unmarked {a : Token m n} (b : Label m n)
    (h : a.kind = .I) (e : Sign.plus (some i) ∉ t) :
    Sign.plus (some i) ∉ pair a.A b t := by
  simp [pair,decorated,outA,grants,outB,stamp,mark,initial_mark h,plain_miss,e]

theorem launch_unmarked (M : Machine m n) (input : Config m n) (i : Nat) :
    Sign.plus (some i) ∉ (program M input i).launch := by
  have o : Sign.plus (some i) ∉ opening M input := by
    intro e
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp e
    have f := fixed_regular hp
    have knd : p.1.kind = .I := by
      obtain ⟨j,_,r⟩ := List.mem_filterMap.mp hp
      split at r
      · cases r; rfl
      · contradiction
    have u : Sign.plus (some i) ∉ packet M p := by
      apply pair_unmarked _ knd
      rw [finish,ite_eq_right f.2.1]
      simp [tail,plain_miss]
    simp [front,u] at h
  have e : Sign.plus (some i) ∉ firstEnd M input := by
    apply pair_unmarked _ rfl
    simp [qEnd,core,qFront,plain_miss]
  simp only [Program.launch,program]
  rw [rest_eq]
  simp [padded,firstPart,secondPart,front,e,o,header,grant,outB,tail,plain_miss]

def launchD (M : Machine m n) (input : Config m n) (v : Word) :=
    outB (k m n) (firstD M input) (tail (k m n) (color (firstD M input).datum.kind) v)

def launchRem (M : Machine m n) (input : Config m n) (v : Word) :=
    remA M (launch M input) (qx m n (launchD M input v)) 0

theorem launch_spelling (M : Machine m n) (input : Config m n) (v : Word) :
    (Sign.minus :: rest M input) ++ v = front (3*k m n) (launchRem M input v) := by
  rw [rest_eq,first_row,List.append_assoc,front_append,suffix_append,
    qstart (PacketRows.launch_packed M input) _ (qlaunch M input)]
  rw [show qEnd m n ++ (secondPart M input ++ v) = qx m n (launchD M input v) by
    simp only [qx,launchD,secondPart,header,grant,tail,outB,List.append_nil,List.append_assoc]]
  unfold front
  rw [← List.append_assoc,List.replicate_append_replicate,show 2*k m n+k m n = 3*k m n by omega]
  rfl

theorem launchRem_append (M : Machine m n) (input : Config m n) (a b : Word) :
    launchRem M input (a ++ b) = launchRem M input a ++ b := by
  refine List.append_cancel_left (show List.replicate (3*k m n) Sign.minus ++ _ = _ from ?_)
  change front (3*k m n) _ = front (3*k m n) _
  rw [← front_append,← launch_spelling,← launch_spelling,List.append_assoc]

theorem launchD_part (h : Part i s v x) :
    Part i s (plain (preB (k m n-1)) ++ launchD M input v)
      (preB (k m n-1) ++ launchTarget M input x) := by
  apply Part.prepend
  obtain ⟨a,b,rfl,e,rfl⟩ := h
  exact ⟨launchD M input a,b,by simp [launchD,outB,tail],e,by simp [launchTarget,launchD]⟩

theorem launch_view (hv : (program M input i).Tail v)
    (f : Part i s ((program M input i).launch ++ v) x) :
    ∃ u y, Part i s v y ∧
      Part i s (launchRem M input v) (Seams.outA (k m n) false (slotsA (firstA M input)) u) ∧
      Seams.Catalogue (k m n) (slotsA (firstA M input)) (launchTarget M input y)
        (Seams.initial (k m n) (slotsA (firstA M input)) u) ∧
      x = run (program M input i).m P ++
        Seams.initial (k m n) (slotsA (firstA M input)) u := by
  obtain ⟨y,h,fx⟩ := f.pull hv.entry.ne (launch_unmarked M input i)
  have cat := launch_catalogue hv h.cut
  obtain ⟨a,b,hvab,e,hy⟩ := h
  subst v y
  let z := (post M (launch M input) (qx m n (launchD M input a)) 0).map bit
  have eq : (launchRem M input a).map bit =
      Seams.outA (k m n) false (slotsA (firstA M input)) z := by
    unfold launchRem remA
    rw [bit_outA,initial_mark (a := (launch M input).atPos 0) rfl]
    rfl
  have all : (Sign.minus :: rest M input).map bit ++ a.map bit =
      Seams.initial (k m n) (slotsA (firstA M input)) z := by
    rw [← List.map_append,launch_spelling,bit_front,eq]
    rfl
  refine ⟨z,a.map bit,⟨a,b,rfl,e,rfl⟩,
    ⟨launchRem M input a,b,launchRem_append ..,e,eq.symm⟩,all ▸ cat,?_⟩
  rw [fx,← all,Program.launch,padded,List.map_append,List.append_assoc,List.map_replicate]
  rfl

theorem launch_read (hv : (program M input i).Tail v)
    (acc : Accepts i ((program M input i).launch ++ v)) :
    ∃ s, ReadingAt i s (plain (preB (k m n-1)) ++ launchD M input v) (launchRem M input v) := by
  obtain ⟨a,b,t,ha,hb,r⟩ := acc
  have f : Part i true ((program M input i).launch ++ v) (a.map bit) :=
    ⟨a,_,ha,⟨t,rfl⟩,rfl⟩
  have g : Part i false ((program M input i).launch ++ v) (b.map bit) :=
    ⟨b,_,hb,rfl,rfl⟩
  obtain ⟨u,_,fa,pa,ca,ea⟩ := launch_view hv f
  obtain ⟨w,_,fb,pb,cb,eb⟩ := launch_view hv g
  rw [ea,eb] at r
  have hk := k_ge m n
  rcases Seams.launch_force Certificate.checked_true (by omega) ca cb r with h | h
  · exact ⟨false,(ReadingAt.pack pa (launchD_part fb) h).swap⟩
  · exact ⟨true,(ReadingAt.pack pb (launchD_part fa) h).swap⟩

end G3.Encoding
