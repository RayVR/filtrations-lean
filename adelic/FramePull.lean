import GraphImages

/-!
# Reduction of a subgroup diagram

The inverse image under a surjective ring map reflects
the order. For the image of an ideal, it adds exactly
the kernel of the reduction.
-/

noncomputable section
open Set Function

namespace HeightGeometry.Coordinates
variable {R : Type} [CommRing R]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {S : Type} [CommRing S] (f : R →+* S)

def three : R × R × R →+ S × S × S :=
  f.toAddMonoidHom.prodMap (f.toAddMonoidHom.prodMap f.toAddMonoidHom)

theorem three_onto (hf : Surjective f) : Surjective (three f) := by
  rintro ⟨s,t,u⟩
  obtain ⟨a,rfl⟩ := hf s
  obtain ⟨b,rfl⟩ := hf t
  obtain ⟨c,rfl⟩ := hf u
  exact ⟨(a,b,c),rfl⟩

theorem pull_le (hf : Surjective f) (H J : Sub S) :
    H.comap (three f) ≤ J.comap (three f) ↔ H ≤ J := by
  refine ⟨fun le => ?_,AddSubgroup.comap_mono⟩
  have h := AddSubgroup.map_mono (f := three f) le
  rwa [AddSubgroup.map_comap_eq_self_of_surjective (three_onto f hf),
    AddSubgroup.map_comap_eq_self_of_surjective (three_onto f hf)] at h

theorem pull_values (hf : Surjective f) (I : Ideal R) :
    (values (Ideal.map f I)).comap (three f) = values (I ⊔ RingHom.ker f) := by
  rw [← Ideal.comap_map_of_surjective' f hf I]
  ext ⟨s,t,u⟩
  change (f s,f t,f u) ∈ values (Ideal.map f I) ↔ _
  rw [mem_values,mem_values]
  rfl

theorem index_values (I : Ideal R) : (values I).index = I.toAddSubgroup.index := by
  rw [values,AddSubgroup.index_prod,AddSubgroup.index_prod,AddSubgroup.index_top,
    one_mul,mul_one]

end HeightGeometry.Coordinates
