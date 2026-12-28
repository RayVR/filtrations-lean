import CutEnergy

/-!
# An obstruction for any joint law of scalar scores

If all short translations cost at most B and the
specified translation costs at least A, then A ≤ 4B.
No independence or density assumption enters the proof.
-/

noncomputable section
namespace HeightGeometry.CutMetric

variable {G U V : Type} [AddCommGroup G] [AddCommGroup U] [AddCommGroup V]
  [Fintype G] [Fintype U] [Fintype V]
  (r : U → V → G) (t : G)
  (add₁ : ∀ u w v, r (u+w) v = r u v + r w v)
  (add₂ : ∀ u v z, r u (v+z) = r u v + r u z)
  (gen : ∀ f : G → ℝ, (∀ u v x, f (x+r u v) = f x) → ∀ x, f (x+t) = f x)
  (two : ∀ a : G, a+a = 0)
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (s : G → Ω → ℝ)
  (i : ∀ x y, Integrable (fun ω => |s x ω - s y ω|) μ)
  {A B : ℝ}
  (lo : ∀ x, A ≤ ∫ ω, |s (x+t) ω - s x ω| ∂μ)
  (hi : ∀ u v x, (∫ ω, |s (x+r u v) ω - s x ω| ∂μ) ≤ B)

include add₁ add₂ gen two i lo hi in
theorem score_bound : A ≤ 4 * B := by
  let f := fun a ω => distanceSum (fun x => s x ω) a
  have h (a : G) : Integrable (f a) μ ∧
      (∫ ω, f a ω ∂μ) = ∑ x, ∫ ω, |s (x+a) ω - s x ω| ∂μ :=
    ⟨integrable_finsetSum _ (fun x _ => i (x+a) x),
      integral_finsetSum _ (fun x _ => i (x+a) x)⟩
  have low : Fintype.card G * A ≤ (∫ ω, f t ω ∂μ) := by
    rw [(h t).2]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun x _ => lo x
  have high (u v) : (∫ ω, f (r u v) ω ∂μ) ≤ Fintype.card G * B := by
    rw [(h _).2]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun x _ => hi u v x
  have ir (u v) (_ : v ∈ Finset.univ) := (h (r u v)).1
  have j (u) (_ : u ∈ Finset.univ) := integrable_finsetSum _ (ir u)
  have l := integral_mono ((h t).1.const_mul ((Fintype.card U:ℝ)*Fintype.card V))
    ((integrable_finsetSum _ j).const_mul 4) (fun ω => scalar_bound r t add₁ add₂ gen two (fun x => s x ω))
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ j] at l
  simp only [fun u => integral_finsetSum _ (ir u)] at l
  have bound := (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤
    (Fintype.card U:ℝ)*Fintype.card V)).trans (l.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
        Finset.sum_le_sum (s := Finset.univ) fun v _ => high u v) (by norm_num)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  have pos : 0 < (Fintype.card U:ℝ)*Fintype.card V*Fintype.card G := by positivity
  apply le_of_mul_le_mul_left _ pos
  linarith only [bound]

end HeightGeometry.CutMetric
