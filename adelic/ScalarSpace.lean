import PencilSum

/-!
# The scalar index with its exact coefficient

Divide the scalar row by its absolute value. The fraction
fits in the unit box. Its kernel is zero, so the coefficient
of the logarithm is the rank of the given subspace.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}

local notation "Id" => (1 : Matrix Unit Unit (𝓞 F))

theorem integer_row_mass (j : Unit) (n : ℤ) :
    Tensor.mass (((n : 𝓞 F) • Id) j) = (n.natAbs : ℝ) := by
  have hn : house (n : F) = (n.natAbs : ℝ) := by
    rw [house_intCast,← Int.natCast_natAbs,Int.cast_natCast]
  simp [Tensor.mass,hn]

theorem scalar_space_bound {T : X.M.Sub Unit} (ht : IsDefinableFrom X.steps T) :
    ∃ E : ℝ, ∀ n : ℤ, n ≠ 0 → ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      ∑ v ∈ s, v.normalizedLogNorm * (X.lattices v).index ((n : 𝓞 F) • Id) T ≤
        Real.log n.natAbs * dim T + E := by
  let A : X.Definable := ⟨T,ht⟩
  let Z : X.Definable := ⟨(⊥ : X.M.Sub Unit),.bot⟩
  refine ⟨X.boxDeg 0 T + X.η A - X.η Z,?_⟩
  intro n hn s
  let p := (n : 𝓞 F) • Id
  have image : T.map (p.mapAlgebraMap F) = T := by
    have eq : p.mapAlgebraMap F = (n : F) • (1 : Matrix Unit Unit F) := by
      ext
      simp [p]
    rw [eq,Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr
      (Int.cast_ne_zero.mpr hn)),Sub.map_one]
  let D : X.Presentation T := ⟨A,p,⟨n.natAbs,Int.natAbs_pos.mpr hn⟩,image⟩
  have kernel : D.kernel = Z := by
    apply GaussianModel.Definable.mk_congr
    change T.infKer (p.mapAlgebraMap F) = ⊥
    have rank := dim_map_add_dim_infKer (p.mapAlgebraMap F) T
    rw [image] at rank
    exact (eq_of_le_of_val_le bot_le
      (by rw [show val (⊥ : X.M.Sub Unit) = 0 from dim_bot]; linarith only [rank])).symm
  have fit : D.FitsIn 0 := by
    intro j
    change Tensor.mass (p j) ≤ (n.natAbs : ℝ) * Real.exp 0
    rw [Real.exp_zero,mul_one]
    exact (integer_row_mass j n).le
  have cost := fit.le_boxDeg
  unfold Presentation.deg at cost
  rw [kernel] at cost
  have sum : ∑ v ∈ s, v.normalizedLogNorm * (X.lattices v).index p T ≤ D.index :=
    (D.hasSum_index.summable.sum_le_tsum s (fun v _ => D.mul_index_nonneg v)).trans_eq
      D.hasSum_index.tsum_eq
  change X.η Z + D.index - X.η A - Real.log n.natAbs * dim T ≤ _ at cost
  exact sum.trans (by linarith only [cost])

end JetGeometry
