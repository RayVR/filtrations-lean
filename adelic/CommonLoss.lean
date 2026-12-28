import ScalarRow
import DivisorDiamond

/-!
# A common divisor controls changes on bounded probes

Use the lesser of two bounds at each place. The changed
row costs its index. Both pairings also have absolute
value bounded by the order of the test times the two norms.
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
variable {A D : X.M.Sub Unit} (h : IsCompl A D)
  (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (v : HeightOneSpectrum (𝓞 F))
local notation "L" => (LocalLattices.toIntegralStructure (X.lattices v))
local notation "p" => (scaleRow (1 : 𝓞 F))
local notation "G" => (Sub.directSum A D)
local notation "K" => (PlaceModule.IntegralStructure.index L p G)
local notation "J" => (PlaceModule.IntegralStructure.index L c W)
local notation "f" => (splitScale h (n : F) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))
local notation "φ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction f))

private theorem min_cost {a b x y d B R : ℝ}
    (x0 : 0 ≤ x) (y0 : a ≤ y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (bp : 0 ≤ B) (rp : 0 ≤ R)
    (first : d ≤ 2 * B * (8 * (x + y))) (second : d ≤ 2 * B * R * b) :
    d ≤ (16 + 2 * R) * B * (x + (y - a) + min b a) := by
  rcases le_total b a with small | big
  · rw [min_eq_left small]
    have low : b ≤ x + (y - a) + b := by linarith only [x0,y0]
    refine second.trans (mul_le_mul ?_ low b0 (by positivity))
    linarith only [bp]
  rw [min_eq_right big,add_assoc x,sub_add_cancel]
  have yp := a0.trans y0
  linarith only [first,show 0 ≤ 2 * R * B * (x + y) by positivity]

include hn ha hd h in
theorem common_loss (m : ℕ) (hm : 0 < m) (y x : X.M.Filtration) (B R : ℝ≥0) :
    let u := y.truncate B
    let w := x.truncate R
    let t := divisor (m : 𝓞 F) v
    let P := (L).pairing
    |P.pair (u.map φ) (t • w.map φ) - P.pair u (t • w)| ≤
      (16 + 2 * R) * B * (K + (J - divisor (n : 𝓞 F) v) +
        divisor ((m.gcd n) : 𝓞 F) v) := by
  intro u w t P
  have k0 : 0 ≤ K := Real.iSup_nonneg ((L).truncatedIndex_nonneg _ _)
  rw [order_gcd hm hn,NNReal.coe_min]
  refine min_cost k0 (scalar_index_lower X n hn v) (by positivity) (by positivity) B.2 R.2 ?_ ?_
  · have bound := scalar_row_probe X n hn h ha hd v (t • w) y
      ((isBounded_truncate x R).smul t) B
    rw [RealFiltration.map_smul] at bound
    exact bound
  have b : ‖u‖ ≤ B := by simpa using (isBounded_truncate y B).norm_le B.2
  have c' : ‖w‖ ≤ R := by simpa using (isBounded_truncate x R).norm_le R.2
  have iso := isConeEmbedding_map φ (f).app_inf
  have changed := P.abs_pair_le (u.map φ) (t • w.map φ)
  have orig := P.abs_pair_le u (t • w)
  simp only [CatZeroCone.norm_smul,one_mul,iso.norm_map] at changed orig
  have cap : t * ‖w‖ * ‖u‖ ≤ t * (R:ℝ) * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left c' t.2) b (CatZeroCone.norm_nonneg _) (mul_nonneg t.2 R.2)
  exact (abs_sub _ _).trans ((add_le_add changed orig).trans (by
    change _ ≤ 2 * (B:ℝ) * R * t
    linarith only [cap]))

end JetGeometry
