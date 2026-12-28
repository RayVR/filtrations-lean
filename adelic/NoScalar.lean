import RankDistortion
import RankSweep

/-!
# No uniform scalar model for two-column sweeps

Any constant distortion fails already for one fixed
modulus and the row [1,1]. All columns in each test
family use the same coefficient vector and zero shift.
The score law and its scale may depend on the family.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile Branch MeasureTheory
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (d : ℕ+)
local notation "T" => (Unit ⊕ Unit)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
open scoped NNReal
local notation "Mat(" n ")" => (Matrix (Fin n) (Fin n) (ZMod 2))

theorem no_scalar_bound (hd : 1 < d) (C : ℝ) (hc : 0 ≤ C) :
    ∃ (n : ℕ) (ξ : Site →₀ ℝ) (g : Mat(n) → LocalPerm),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (s : Mat(n) → Ω → ℝ),
        (∀ P Q, Integrable (fun ω => |s P ω - s Q ω|) ν) →
        ∀ a : ℝ, 0 < a → ¬ ∀ P Q,
          a * pairCost A d ξ (g P) (g Q) ≤ (∫ ω, |s P ω - s Q ω| ∂ν) ∧
          (∫ ω, |s P ω - s Q ω| ∂ν) ≤ C * a * pairCost A d ξ (g P) (g Q) := by
  obtain ⟨n,big⟩ := exists_nat_gt ((4*C)^2)
  obtain ⟨ρ,_,_,law⟩ := Frame.frame_exists A
  have pos := (mean_scale A ρ law).1
  obtain ⟨ξ,g,cost⟩ := graph_cost A ρ law (ZMod 2) (Fin n)
  refine ⟨n,ξ,g,?_⟩
  intro Ω m ν s i a ha hbound
  let k := Real.log d * (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂ρ) * Real.sqrt (Real.log (Fintype.card (ZMod 2)) / Real.pi)
  have kd : 0 < Real.log d :=
    Real.log_pos (Nat.one_lt_cast.mpr (show 1 < (d:ℕ) from hd))
  have kq : 0 < Real.log (Fintype.card (ZMod 2)) := Real.log_pos
    (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have kp : 0 < k := mul_pos (mul_pos kd pos) (Real.sqrt_pos.mpr (div_pos kq Real.pi_pos))
  have e := CutMetric.rank_distortion (μ := ν) s i (a := a*k) (b := C*a*k)
    (fun P Q => by simpa only [cost,mul_assoc,k] using (hbound P Q).1)
    (fun P Q => by simpa only [cost,mul_assoc,k] using (hbound P Q).2)
    (mul_nonneg (mul_nonneg hc ha.le) kp.le)
  rw [Fintype.card_fin] at e
  have gt : 4*C < Real.sqrt n := (Real.lt_sqrt (by positivity)).mpr big
  have f := mul_lt_mul_of_pos_left gt (mul_pos ha kp)
  linarith only [e,f]

end HeightGeometry.Tower
