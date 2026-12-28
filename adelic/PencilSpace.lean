import PencilRanks
import SplitBoxGap

/-!
# A projective line in the interval from C ∩ D to C + D

The same source works at all points, including infinity.
Only the two scalar entries of the output row vary.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
variable {F : Type} [Field F] {M : RankModule F}

def pencilSource (A C D : M.Sub Unit) : M.Sub J :=
  (C ⊓ D).directSum (splitLift A D C)

def pencilSpace (A C D : M.Sub Unit) (p q : F) : M.Sub Unit :=
  (pencilSource A C D).map (pencilRow p q)

variable {A C D : M.Sub Unit}
  (h : IsCompl A D) (g : IsCompl A C)
local notation "W" => (C ⊔ D)
local notation "H" => (A ⊓ W)
local notation "I" => (C ⊓ D)
local notation "B" => (pencilSource A C D)
local notation "R" => (splitRelation A C D)
local notation "Y" => (pencilSpace A C D)

theorem pencil_defined {𝒰 : Set (M.Sub Unit)}
    (ha : IsDefinableFrom 𝒰 A) (hc : IsDefinableFrom 𝒰 C) (hd : IsDefinableFrom 𝒰 D) :
    IsDefinableFrom 𝒰 B :=
  (hc.inf hd).directSum ((ha.directSum hd).infComap _ hc)

theorem pencil_inside {a d : Unit → M.Carrier} (ha : a ∈ A) (hd : d ∈ D)
    (hc : a + d ∈ C) : a ∈ H := by
  apply Sub.mem_inf.mpr
  exact ⟨ha,Sub.mem_sup.mpr ⟨_,hc,-d,neg_mem hd,by abel⟩⟩

theorem pencil_projection : (B).map (secondRow F) = H := by
  refine Sub.ext fun a => ?_
  constructor
  · intro hx
    obtain ⟨x,mem,rfl⟩ := Sub.mem_map.mp hx
    obtain ⟨_,mem⟩ := Sub.mem_directSum.mp mem
    obtain ⟨ha,hd,hc⟩ := splitLift_mem.mp mem
    rw [secondRow_apply]
    exact pencil_inside ha hd hc
  intro hx
  obtain ⟨ha,mem⟩ := Sub.mem_inf.mp hx
  obtain ⟨c,hc,d,hd,eq⟩ := Sub.mem_sup.mp mem
  have he : a + -d = c := by rw [← eq]; abel
  exact Sub.mem_map.mpr ⟨Sum.elim 0 (Sum.elim a (-d)),Sub.mem_directSum.mpr
    ⟨zero_mem _,splitLift_mem.mpr ⟨ha,neg_mem hd,he.symm ▸ hc⟩⟩,secondRow_apply _⟩

theorem pencil_lift_le (p q : F) : (B).map (pencilLift p q) ≤ R := by
  rintro _ hx
  obtain ⟨x,mem,rfl⟩ := Sub.mem_map.mp hx
  obtain ⟨vi,mem⟩ := Sub.mem_directSum.mp mem
  obtain ⟨ci,di⟩ := Sub.mem_inf.mp vi
  obtain ⟨ha,hd,hc⟩ := splitLift_mem.mp mem
  have desc : R = (H).directSum (splitLift A D C) := by simp [splitRelation,splitLift,scaleRow]
  rw [pencilLift_apply,desc]
  refine Sub.mem_directSum.mpr ⟨subspace_smul p (pencil_inside ha hd hc),?_⟩
  change Sum.elim (q • (x ∘ Sum.inr ∘ Sum.inl))
    (x ∘ Sum.inl + q • (x ∘ Sum.inr ∘ Sum.inr)) ∈ splitLift A D C
  refine splitLift_mem.mpr ⟨subspace_smul q ha,add_mem di (subspace_smul q hd),?_⟩
  have sum := add_mem ci (subspace_smul q hc)
  rw [smul_add,add_left_comm] at sum
  exact sum

theorem pencil_interval (p q : F) : I ≤ Y p q ∧ Y p q ≤ W := by
  constructor
  · intro x hx
    refine Sub.mem_map.mpr ⟨Sum.elim x 0,Sub.mem_directSum.mpr ⟨hx,zero_mem _⟩,?_⟩
    funext j
    simp [pencilRow_apply,Function.comp_def]
  rintro _ hx
  obtain ⟨x,mem,rfl⟩ := Sub.mem_map.mp hx
  obtain ⟨hi,mem⟩ := Sub.mem_directSum.mp mem
  obtain ⟨ha,hd,hc⟩ := splitLift_mem.mp mem
  have a := (Sub.mem_inf.mp (pencil_inside ha hd hc)).2
  rw [pencilRow_apply]
  have le : D ≤ W := le_sup_right
  exact add_mem (le (Sub.mem_inf.mp hi).2) (add_mem (subspace_smul p a) (le (subspace_smul q hd)))

end JetGeometry
