import RotationLaw
import NormTransport

/-!
# Sums of two unit weights

The constant filtration and a single Gaussian profile
supply every length in the interval from zero to two.
The argument uses the normalization at the binary block.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit Filter Topology FiltrationCone
  Discrete Discrete.PartitionProfile RealFiltration
open scoped RealInnerProductSpace NNReal

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F]

theorem unit_chords (A : FiltrationCone F) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 2) :
    ∃ x y : A, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x ∔ y‖ = r := by
  let G := A.toGaussianModel
  let u := G.filtration (block 1 {(2,0)})
  have norm : ‖u‖^2 = Real.log 2 := G.norm_sq_eq
  have mean : u.mean = 0 := rotation_mean G _
  let b := r^2 / 2 - 1
  have bound : b^2 ≤ 1 := by
    have h : b ∈ Set.Icc (-1:ℝ) 1 := by
      unfold b
      constructor <;> nlinarith [hr.1,hr.2]
    nlinarith [h.1,h.2]
  let a : ℝ≥0 := ⟨Real.sqrt ((1-b^2)/Real.log 2),Real.sqrt_nonneg _⟩
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have weight : (a:ℝ)^2 * Real.log 2 = 1-b^2 :=
    (congrArg (· * Real.log 2) (Real.sq_sqrt
      (div_nonneg (sub_nonneg.mpr bound) pos.le))).trans (div_mul_cancel₀ _ pos.ne')
  let v := a • u
  have center : v.mean = 0 := by rw [show v = a • u from rfl,mean_smul,mean,mul_zero]
  have size : ‖v‖^2 = 1-b^2 := by
    unfold v
    rw [CatZeroCone.norm_smul,mul_pow,norm,weight]
  let x := v.shift b
  let y : G.M.Filtration := RealFiltration.const 1
  have m : x.mean = b := by
    unfold x
    rw [mean_shift,center,RankModule.val_top_unit,mul_one,zero_add]
  have hx : ‖x‖ = 1 := by
    apply (sq_eq_sq₀ (CatZeroCone.norm_nonneg _) zero_le_one).mp
    rw [← CatZeroCone.inner_self,show x = v.shift b from rfl,RealFiltration.inner_shift,
      RealFiltration.shift_inner,CatZeroCone.inner_self,center,size,m]
    ring
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [RealFiltration.norm_const,RankModule.val_top_unit,Real.sqrt_one,abs_one,one_mul]
  have len : ‖x ∔ y‖ = r := by
    apply (sq_eq_sq₀ (CatZeroCone.norm_nonneg _) hr.1).mp
    rw [norm_coneAdd_sq,hx,hy,show y = RealFiltration.const 1 from rfl,inner_const_right,m]
    unfold b
    ring
  let j := ofConst (hyperfilter ℕ) (Z := G.M.Filtration)
  have iso : IsConeEmbedding j := isConeEmbedding_ofConst
  exact ⟨j x,j y,(iso.norm_map _).trans hx,(iso.norm_map _).trans hy,
    (congrArg (‖·‖) (iso.map_coneAdd x y).symm).trans ((iso.norm_map _).trans len)⟩

end JetGeometry
