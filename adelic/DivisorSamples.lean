import Spectrum
import MarkedHeight

/-!
# Necessary conditions on the integer samples

Each prime contributes a concave sequence. The last
slope vanishes on the closure of finite heights.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

open scoped fwdDiff
local notation "resp(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • d))
open HeightGeometry

theorem divisor_samples {y d : X} (u : 𝓞 F) (n : ℕ) :
    resp(u,y,d,n) =
      ∑ v ∈ (divisor u).support, v.normalizedLogNorm *
        profile v.pairing y (divisor u v • d) n := by
  simp only [BusemannPairing.excess,divisorPairing_pair subset_rfl,
    normalizedLogAbsNorm_eq_sum_of_subset (u := u) subset_rfl,profile,
    CatZeroCone.inner_smul_right,one_mul,Finset.sum_mul,← Finset.sum_sub_distrib,
    mul_sub,smul_comm (n:ℝ≥0)]
  apply sum_congr rfl
  intro v _
  ring

theorem sample_conditions {y d : X} (hy : y ∈ closure {z : X | ∃ b, HeightLE z b})
    (hd : d ∈ closure {z : X | ∃ b, HeightLE z b}) (u : 𝓞 F) :
    let f := fun n : ℕ => resp(u,y,d,n)
    f 0 = 0 ∧ Monotone f ∧ Antitone (Δ_[1] f) ∧ Tendsto (Δ_[1] f) atTop (𝓝 0) := by
  intro f
  let s := (divisor u).support
  let g (v : HeightOneSpectrum (𝓞 F)) := profile v.pairing y (divisor u v • d)
  have diff (n : ℕ) : Δ_[1] f n = ∑ v ∈ s, v.normalizedLogNorm * Δ_[1] (g v) n := by
    simp only [fwdDiff,f,divisor_samples,g,s,mul_sub,sum_sub_distrib]
  have anti (v : HeightOneSpectrum (𝓞 F)) : Antitone (Δ_[1] (g v)) :=
    increments_antitone v y _ NNReal.factorial_pos
  refine ⟨?_,?_,?_,?_⟩
  · simp [f,divisor_samples,profile_zero]
  · intro n m le
    unfold f
    rw [divisor_samples,divisor_samples]
    exact sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (profile_monotone _ _ _ le) v.normalizedLogNorm_pos.le
  · intro n m le
    rw [diff,diff]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (anti v le) v.normalizedLogNorm_pos.le
  have lim (v : HeightOneSpectrum (𝓞 F)) : Tendsto (Δ_[1] (g v)) atTop (𝓝 0) := by
    have l := Depth.limit (profile_monotone _ _ _) (anti v)
    rw [show Depth.residual (g v) = 0 from no_residual v hy (height_smul hd _)] at l
    exact l
  have total := tendsto_finsetSum s fun v _ => (lim v).const_mul v.normalizedLogNorm
  simp only [mul_zero,sum_const_zero] at total
  exact total.congr fun n => (diff n).symm

end JetGeometry
