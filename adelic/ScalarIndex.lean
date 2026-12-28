import ImagePair
import New.Model.Adelic.LocalPairing

/-!
# The cost of scalar multiplication

At a prime the index of n on the full module dominates its
order. The sum of all discrepancies has a uniform bound.
The height of the kernel is constant for nonzero n.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  PlaceModule PlaceModule.IntegralStructure RealFiltration CatZeroCone AdelicModel
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (X : AdelicModel F)
variable (n : ℕ) (hn : 0 < n)
local notation "I" => (1 : Matrix Unit Unit (𝓞 F))
local notation "W" => (⊤ : X.M.Sub Unit)
local notation "c" => ((n : 𝓞 F) • I)

include hn in
theorem scalar_image_top :
    (W).map ((c).mapAlgebraMap F) = ⊤ := by
  have eq : (c).mapAlgebraMap F = (n : F) • (1 : Matrix Unit Unit F) := by
    ext
    simp [Matrix.mapAlgebraMap]
  rw [eq,Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hn.ne')),Sub.map_one]

theorem scalar_finite (v : HeightOneSpectrum (𝓞 F)) : (X.lattices v).HasFiniteIndex c W :=
  ⟨_,Set.forall_mem_range.mpr (X.truncatedIndex_le ⟨W,.top⟩ c v)⟩

include hn in
theorem scalar_index_lower (v : HeightOneSpectrum (𝓞 F)) :
    (divisor (n : 𝓞 F) v : ℝ) ≤ (X.lattices v).index c W := by
  let L := X.lattices v
  obtain ⟨i,ord,mem⟩ := exists_divisor_eq (n : 𝓞 F) v
  have moves : c ∈ L.reesHom W 0 ((0 : X.M.Filtration).shift (-(i : ℝ))) :=
    L.smul_mem_reesHom L.mem_reesHom_self (L.pow_le_annihilator _ mem)
  have price := image_pair L.toIntegralStructure (scalar_finite X n v) moves
  rw [scalar_image_top X n hn,FiltrationPairing.shift_right,
    BusemannPairing.zero_right,mean_indicator] at price
  rw [ord,NNReal.coe_natCast]
  rw [show val W = 1 from by simp] at price
  linarith only [price]

theorem scalar_index_total :
    ∃ E : ℝ, ∀ n : ℕ, 0 < n → ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
    ∑ v ∈ s, v.normalizedLogNorm * ((X.lattices v).index
      ((n : 𝓞 F) • (1 : Matrix Unit Unit (𝓞 F))) W - divisor (n : 𝓞 F) v) ≤ E := by
  classical
  let A : X.Definable := ⟨W,.top⟩
  let Z : X.Definable := ⟨(⊥ : X.M.Sub Unit),.bot⟩
  refine ⟨X.η A + Real.log 2 - X.η Z,?_⟩
  intro u hu s
  let p := (u : 𝓞 F) • (1 : Matrix Unit Unit (𝓞 F))
  let B : X.Presentation W := ⟨A,p,1,scalar_image_top X u hu⟩
  have kernel : B.kernel = Z := by
    apply GaussianModel.Definable.mk_congr
    change (W).infKer (p.mapAlgebraMap F) = ⊥
    have rank := dim_map_add_dim_infKer (p.mapAlgebraMap F) W
    rw [scalar_image_top X u hu] at rank
    exact MetricLattice.eq_of_le_of_val_le bot_le
      (by rw [show val (⊥ : X.M.Sub Unit) = 0 from dim_bot]; linarith only [rank]) |>.symm
  have size : p.hadamardSize ≤ Real.log u + Real.log 2 := by
    have houseU : house (u:F) = u := by simpa using house_intCast (K := F) (u : ℤ)
    have h : (1:ℝ) ≤ u := by exact_mod_cast hu
    rw [← Real.log_mul (by positivity) (by positivity)]
    simp [p,hadamardSize,Tensor.mass,houseU]
    apply Real.log_le_log (by positivity)
    linarith
  let t := s ∪ (divisor (u : 𝓞 F)).support
  have ub := B.sum_mul_index_le t
  rw [kernel] at ub
  have sum : ∑ v ∈ t, v.normalizedLogNorm * (divisor (u : 𝓞 F) v : ℝ) = Real.log u := by
    simpa using (normalizedLogAbsNorm_eq_sum_of_subset (u := (u : 𝓞 F))
      (s := t) Finset.subset_union_right).symm
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (show s ⊆ t from Finset.subset_union_left)
    (fun v _ _ => mul_nonneg v.normalizedLogNorm_pos.le (sub_nonneg.mpr (scalar_index_lower X u hu v))))
  simp only [mul_sub,Finset.sum_sub_distrib,sum]
  change ∑ v ∈ t, v.normalizedLogNorm * (X.lattices v).index B.p B.A.sub -
    Real.log u ≤ X.η B.A + Real.log 2 - X.η Z
  change B.p.hadamardSize ≤ _ at size
  linarith only [ub,size]

end JetGeometry
