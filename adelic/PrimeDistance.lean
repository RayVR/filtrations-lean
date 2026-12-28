import PrimeLimit

/-!
# One sequence at one fixed prime

Use the integers n as centres and take depth (1 + log(n+1))².
At every centre four values of the lattice pairing give one
scalar. Its limit is the squared distance. For jet curves all
four inputs are explicit digit points.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

open HeightGeometry
open scoped House

local notation "r(" n ")" => Real.toNNReal (1 + Real.log ((n : ℝ)+1)) ^ 2
local notation "u(" n ")" => (((n : 𝓞 F) : F) : OnePoint F)

theorem prime_integers (v : HeightOneSpectrum (𝓞 F))
    (left : Ω ∈ heightClosure A) (right : Ψ ∈ heightClosure A) :
    Tendsto (fun n : ℕ => v.pairing.pair (Ω.fibre (u(n))) ((r(n)) • Ψ.fibre (u(n))) /
      ((r(n) : ℝ≥0) : ℝ)) atTop (𝓝 ⟪Ω,Ψ⟫) := by
  let H (n : ℕ) : ℝ≥0 := n + 1
  have points : Tendsto (fun n : ℕ => u(n)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (OnePoint.coe_injective.comp
      (RingOfIntegers.coe_injective.comp Nat.cast_injective)).tendsto_cofinite
  refine prime_limit (s := fun n : ℕ => ((n : 𝓞 F) : F)) (H := H) (r := fun n => r(n))
    (v := fun _ => v) points (Eventually.of_forall ?_) ?_ left right
  · intro n
    have one : 1 ≤ H n := le_add_self
    refine ⟨one,n,1,by simp,by simp,?_,by simpa using one⟩
    exact le_add_right (NNReal.coe_le_coe.mp (by simp))
  have ln : Tendsto (fun n : ℕ => Real.log (n+1 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have lm := tendsto_atTop_mono (fun n : ℕ =>
    (le_add_of_nonneg_left zero_le_one : Real.log (n+1:ℝ) ≤ 1+Real.log (n+1:ℝ))) ln
  refine (lm.const_mul_atTop v.normalizedLogNorm_pos).congr ?_
  intro n
  have p : 0 < 1 + Real.log ((n : ℝ)+1) := add_pos_of_pos_of_nonneg zero_lt_one
    (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
  simp only [H,NNReal.coe_mul,Real.coe_toNNReal _ p.le,NNReal.coe_add,NNReal.coe_natCast,
    NNReal.coe_one,pow_two,← mul_assoc,mul_div_cancel_right₀ _ p.ne']

theorem prime_distance (v : HeightOneSpectrum (𝓞 F))
    (left : Ω ∈ heightClosure A) (right : Ψ ∈ heightClosure A) :
    Tendsto (fun n : ℕ => mixed v (Ω.fibre (u(n))) (Ψ.fibre (u(n))) (r(n)) /
      ((r(n) : ℝ≥0) : ℝ)) atTop (𝓝 (dist Ω Ψ ^ 2)) := by
  have lim := ((prime_integers v left left).sub (prime_integers v right left)).sub
    ((prime_integers v left right).sub (prime_integers v right right))
  have eq : ⟪Ω,Ω⟫ - ⟪Ψ,Ω⟫ - (⟪Ω,Ψ⟫ - ⟪Ψ,Ψ⟫) = dist Ω Ψ ^ 2 := by
    rw [inner_self,inner_self,CatZeroCone.inner_comm Ψ Ω,dist_sq_eq]
    ring
  simpa only [mixed,sub_div,eq] using lim

/-- The data for the two curves may have different index sets,
weights and random variables. Neither needs good reduction. -/
theorem jet_prime_distance {K : Type} [Fintype K] {a c : I → DigitProfile}
    {b d : K → DigitProfile} {V : SampleSpace → I ⊕ I → 𝓞 F}
    {W : SampleSpace → K ⊕ K → 𝓞 F}
    (v : HeightOneSpectrum (𝓞 F)) (left : IsJetCurve a c V Ω) (right : IsJetCurve b d W Ψ) :
    Tendsto (fun n : ℕ => mixed v
      (A.digitPoint (Sum.elim a c) (taylorCoordsAt (n : 𝓞 F) ∘ V))
      (A.digitPoint (Sum.elim b d) (taylorCoordsAt (n : 𝓞 F) ∘ W)) (r(n)) /
      ((r(n) : ℝ≥0) : ℝ)) atTop (𝓝 (dist Ω Ψ ^ 2)) := by
  simpa only [left.fibre_eq,right.fibre_eq] using
    prime_distance v (jet_height left) (jet_height right)

end JetGeometry
