import OverlapCurve

/-!
# An exact test for a nontrivial invariant subspace

The largest possible excess over the product of the ranks
equals the supremum of d(1-d) over invariant dimensions d.
It suffices to use two copies of the same finite diagram.
-/

noncomputable section
open NumberField RankModule ValuedModule ValuedLattice MetricLattice
  CompleteMetricLattice Filter Topology Discrete Discrete.PartitionProfile
  Gaussian Set
namespace HeightGeometry.Frame
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {I J : Type} [Fintype I] [Fintype J]
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "C(" i ")" => (GaussianModel.action G (Symmetry.copy i))
local notation "apply₀(" f "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction f) X)
local notation "L(" g "," X ")" => apply₀(Act(g),X)
local notation "ι(" i "," X ")" => apply₀(C(i),X)
local notation "W" => (A.M.Sub Unit)
local notation "Vec" => (Site →₀ ℝ)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)

variable (U V : A.M.Sub I)
local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "dist₀(" U "," V ")" => (dist ι(0,U) ι(1,V))
local notation "net(" U "," V "," t ")" => (overlap(U,V) - t * dim V)

local notation "corr(" U "," V ")" => (overlap(U,V) - dim U * dim V)
local notation "spread(" X ")" => (dim X * (1 - dim X))
local notation "gen(" X ")" => (IsDefinableFrom (GaussianModel.steps G) X)

theorem covariance_bound (U V : W) :
    ∃ Z : W, (∀ g : LocalPerm, L(g,Z) = Z) ∧ corr(U,V) ≤ spread(Z) := by
  obtain ⟨Z,h,m,_⟩ := best_overlap A U (dim U) (val_nonneg _)
  refine ⟨Z,h,(m V).trans ?_⟩
  rw [fixed_overlap A U h]
  have q : dim (U ⊓ Z) ≤ dim U := dim_mono inf_le_left
  have r : dim (U ⊓ Z) ≤ dim Z := dim_mono inf_le_right
  have a : 0 ≤ dim Z := val_nonneg _
  have b : dim Z ≤ 1 :=
    (dim_mono (show Z ≤ ⊤ from le_top)).trans (by simp)
  linarith only [mul_le_mul_of_nonneg_right q a,mul_le_mul_of_nonneg_right r (sub_nonneg.mpr b)]

theorem covariance_iff (c : ℝ) :
    (∀ U : W, gen(U) → corr(U,U) ≤ c) ↔
      ∀ Z : W, (∀ g : LocalPerm, L(g,Z) = Z) → spread(Z) ≤ c := by
  constructor
  · intro k Z z
    have e : IsClosed {U : W | corr(U,U) ≤ c} :=
      isClosed_le (by fun_prop) continuous_const
    have h : corr(Z,Z) ≤ c := closure_minimal (fun U u => k U u) e (A.dense Unit Z)
    rw [fixed_overlap A Z z,inf_idem] at h
    linarith only [h]
  intro h U _
  obtain ⟨Z,z,k⟩ := covariance_bound A U U
  exact k.trans (h Z z)

theorem nontrivial_iff :
    (∃ Z : W, (∀ g : LocalPerm, L(g,Z) = Z) ∧ 0 < dim Z ∧ dim Z < 1) ↔
      ∃ U : W, gen(U) ∧ dim U ^ 2 < overlap(U,U) := by
  constructor
  · rintro ⟨Z,z,l,r⟩
    by_contra! k
    have h := (covariance_iff A 0).mp
      (fun U u => sub_nonpos.mpr (by simpa only [sq] using k U u)) Z z
    exact (mul_pos l (sub_pos.mpr r)).not_ge h
  rintro ⟨U,_,e⟩
  obtain ⟨Z,z,h⟩ := covariance_bound A U U
  rw [sq] at e
  have p := lt_of_lt_of_le (sub_pos.mpr e) h
  have a : 0 ≤ dim Z := val_nonneg _
  have b : 0 < 1 - dim Z := pos_of_mul_pos_right p a
  exact ⟨Z,z,pos_of_mul_pos_left p b.le,sub_pos.mp b⟩

end HeightGeometry.Frame
