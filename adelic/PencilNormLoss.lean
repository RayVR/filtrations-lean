import PencilResponse

/-!
# Loss of norm in a pencil

The distance spent to replace the weights cannot also contribute
to the output norm. The two restrictions intersect at the positive
root of (u + d)² + d² = S². Here S is the sum of the input norms
and u is the norm of the original output.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone FiltrationCone Filter Topology Finset
  ParabolicBundle
open scoped NNReal RealInnerProductSpace House

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {I : Type} [Fintype I] {b : I → OnePoint (𝓞 F)} {s : 𝓞 F}
  {ν : I ↪ OnePoint F} (integral : ∀ i, ν i = (b i).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range ν) {Λ : ℝ≥0}
local notation "outAt(" z ")" => (LimitBundleFiltration.fibre (hnFiltration ν z) (s : F))
local notation "H(" x ")" => (lipschitzHeight Λ x)


private theorem two_columns (a d r : I → ℝ) (pos : ∀ i, 0 ≤ r i)
    (rows : ∀ i, a i ^ 2 + d i ^ 2 ≤ r i ^ 2) :
    (∑ i, a i)^2 + (∑ i, d i)^2 ≤ (∑ i, r i)^2 := by
  have cross (i j : I) : a i*a j + d i*d j ≤ r i*r j := by
    have prod := mul_le_mul (rows i) (rows j)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg (pos i) (pos j))
    linarith only [prod,sq_nonneg (a i*d j - a j*d i)]
  simpa only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,sq] using
    (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => cross i j)

private theorem average_square (a : I → ℝ) :
    (Fintype.card I : ℝ)⁻¹ * (∑ i, a i)^2 ≤ ∑ i, (a i)^2 := by
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card I)).eq_or_lt with hz|pos
  · rw [← hz,inv_zero,zero_mul]
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [inv_mul_le_iff₀ pos]
  simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := a))

/-- The gain over the sum of the two separate square bounds. -/
def pencilCorrection (I : Type) [Fintype I] (S u : ℝ) : ℝ :=
  (1 + (Fintype.card I : ℝ)⁻¹) * ((√(2*S^2 - u^2) - u)/2)^2

private theorem output_cost {S u v d : ℝ}
    (pu : 0 ≤ u) (pv : 0 ≤ v) (pd : 0 ≤ d)
    (cap : u ≤ S) (norm : v^2 + d^2 ≤ S^2) (lip : v ≤ u + d) :
    v^2 - (Fintype.card I : ℝ)⁻¹*d^2 ≤ S^2 - pencilCorrection I S u := by
  let c := (Fintype.card I : ℝ)⁻¹
  have pc : 0 ≤ c := by unfold c; positivity
  have sc : c ≤ 1 := by
    unfold c
    cases Fintype.card I with
    | zero => simp
    | succ n => exact inv_le_one_of_one_le₀ (by norm_num)
  let δ := (√(2*S^2-u^2)-u)/2
  have ub := pow_le_pow_left₀ pu cap 2
  have root := Real.sq_sqrt (show 0 ≤ 2*S^2-u^2 by linarith only [ub,sq_nonneg S])
  have eq : (u+δ)^2 + δ^2 = S^2 := by unfold δ; linarith only [root]
  have nn : 0 ≤ δ := by
    unfold δ
    refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    exact le_of_sq_le_sq (by linarith only [root,ub]) (Real.sqrt_nonneg _)
  change v^2 - c*d^2 ≤ S^2 - (1+c)*δ^2
  rcases le_total δ d with le | le
  · have sq := pow_le_pow_left₀ nn le 2
    linarith only [norm,mul_le_mul_of_nonneg_left sq (add_nonneg zero_le_one pc)]
  have sq := pow_le_pow_left₀ pd le 2
  linarith only [pow_le_pow_left₀ pv lip 2,eq,mul_le_mul_of_nonneg_left le pu,
    mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr sc)]

theorem pencil_norm_loss (ν : I ↪ OnePoint F) (s : 𝓞 F) (x y : I → X)
    (short : ∀ i, ‖y i‖^2 + dist (y i) (x i)^2 ≤ ‖x i‖^2) :
    (∑ i, ‖y i‖^2) + ‖(hnFiltration ν y).fibre (s : F)‖^2 ≤
      (∑ i, ‖x i‖^2) + (∑ i, ‖x i‖)^2 -
        pencilCorrection I (∑ i, ‖x i‖) ‖(hnFiltration ν x).fibre (s : F)‖ := by
  let d i := dist (y i) (x i)
  let a := (hnFiltration ν x).fibre (s : F)
  let z := (hnFiltration ν y).fibre (s : F)
  have joint : ‖z‖^2 + (∑ i, d i)^2 ≤ (∑ i, ‖x i‖)^2 :=
    (add_le_add_left (pow_le_pow_left₀ (CatZeroCone.norm_nonneg _)
      (norm_fibre_hnFiltration_le ν y (s : F)) 2) _).trans
        (two_columns (fun i => ‖y i‖) d (fun i => ‖x i‖) (fun _ => CatZeroCone.norm_nonneg _) short)
  have path : ‖z‖ ≤ ‖a‖ + ∑ i, d i := by
    rw [CatZeroCone.norm_def,CatZeroCone.norm_def,add_comm]
    exact (dist_triangle z a 0).trans
      (add_le_add_left (dist_fibre_hnFiltration_le ν y x (s : F)) _)
  have out := output_cost (I := I) (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _)
    (sum_nonneg fun i _ => dist_nonneg) (norm_fibre_hnFiltration_le ν x (s : F)) joint path
  have total := sum_le_sum (s := univ) fun i _ => short i
  rw [sum_add_distrib] at total
  linarith only [out,total,average_square d]

end HeightGeometry.Rate
