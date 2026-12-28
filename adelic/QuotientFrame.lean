import UniformTriple
import New.ModP.Family.Steps

/-!
# Two quotients of a common uniform observation

Take two subgroups H and J and a uniform variable modulo
their intersection. The observations modulo H and J have
a common coordinate modulo the sum. The two additional
coordinates are independent of each other and of this
common coordinate.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {Λ : Type} [AddCommGroup Λ]
  {H J N : AddSubgroup Λ} {u : SampleSpace → Λ}

def residue (H : AddSubgroup Λ) (u : SampleSpace → Λ) := (QuotientAddGroup.mk' H) ∘ u

theorem residue_eq (H : AddSubgroup Λ) (v w : SampleSpace → Λ) (ω ζ : SampleSpace) :
    residue H v ω = residue H w ζ ↔ v ω - w ζ ∈ H :=
  QuotientAddGroup.eq_iff_sub_mem

theorem residue_mono (le : H ≤ J) (h : Uniform (residue H u)) : Uniform (residue J u) := by
  let f := QuotientAddGroup.map H J (AddMonoidHom.id Λ) le
  have s : Surjective f := QuotientAddGroup.map_surjective_of_surjective H J (AddMonoidHom.id Λ)
    (QuotientAddGroup.mk'_surjective J) le
  exact h.comp (IsBalanced.of_surjective_addMonoidHom f s)

theorem residue_pair (H J : AddSubgroup Λ) (u : SampleSpace → Λ) :
    Setoid.ker (residue (H ⊓ J) u) = Setoid.ker (pair (residue H u) (residue J u)) := by
  apply Setoid.ext
  intro ω ζ
  change residue (H ⊓ J) u ω = residue (H ⊓ J) u ζ ↔
    (residue H u ω,residue J u ω) = (residue H u ζ,residue J u ζ)
  rw [Prod.mk.injEq,residue_eq,residue_eq,residue_eq]
  rfl

theorem quotient_frame (h : Uniform (residue (H ⊓ J) u)) :
    ∃ (g : LocalPerm) (I T : Finset Site),
      Setoid.ker (residue H u) = Setoid.ker (g • pattern I) ∧
      Setoid.ker (residue J u) = Setoid.ker (g • pattern T) ∧
      Setoid.ker (residue (H ⊔ J) u) = Setoid.ker (g • pattern (I ∩ T)) ∧
      Setoid.ker (residue (H ⊓ J) u) = Setoid.ker (g • pattern (I ∪ T)) := by
  obtain ⟨A,x,hx,kx⟩ := Uniform.exists_mk_eq (Λ := H) (Λ' := J) (Z := u) h
  have v : Uniform (residue (J ⊓ (H ⊔ J)) u) := by
    rw [inf_eq_left.mpr le_sup_right]
    exact hx.snd
  obtain ⟨B,y,hy,ky⟩ := Uniform.exists_mk_eq (Λ := J) (Λ' := H ⊔ J) (Z := u) v
  change Setoid.ker (pair (residue (J ⊔ (H ⊔ J)) u) y) = Setoid.ker (residue J u) at ky
  rw [sup_eq_right.mpr (show J ≤ H ⊔ J from le_sup_right)] at ky
  have all : Uniform (pair x (pair (residue (H ⊔ J) u) y)) :=
    (hx.independent.mono .rfl (fun _ _ e => ky.ge e)).uniform_pair hx.fst hy.swap
  obtain ⟨g,I,S,T,d,_,a,b,c⟩ := triple all
  have l : Setoid.ker (residue H u) = Setoid.ker (g • pattern (S ∪ I)) :=
    kx.symm.trans (pair_kernel b a)
  have r : Setoid.ker (residue J u) = Setoid.ker (g • pattern (S ∪ T)) :=
    ky.symm.trans (pair_kernel b c)
  have inter : (S ∪ I) ∩ (S ∪ T) = S := by
    ext i
    rw [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun p => p.1.resolve_right (fun e => Finset.disjoint_left.mp d e p.2),
      fun e => ⟨.inl e,Finset.mem_union_left _ e⟩⟩
  exact ⟨g,_,_,l,r,by rwa [inter],(residue_pair H J u).trans (pair_kernel l r)⟩

end HeightGeometry.Observations
