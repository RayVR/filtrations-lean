import PositiveLines

/-!
# Transfer on a finite mesh by nonnegative maxima

At the next mesh point raise the slope by its increment.
The corresponding decrease of the intercept is paid by
adding the same multiple of max(t,s) to the variable part.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
variable {G : ℝ → ℝ}
  (lines : ∀ t, 0 ≤ t → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ G t = a + t*b ∧
    ∀ s, 0 ≤ s → a + s*b ≤ G s)
  {h : ℝ} (pos : 0 < h)
local notation "t(" n ")" => (((n:ℕ):ℝ)*h)
local notation "d(" n ")" => ((G t((n+1)) - G t(n))/h)
local notation "c(" n ")" => (G t(n) - t(n)*d(n))
include lines

variable {ρ σ : ProbabilityMeasure ℝ≥0} {C : ℝ}
  (i : Integrable (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) ρ)
  (j : Integrable (fun v : ℝ≥0 => Real.sqrt (v:ℝ)) σ)
  (ub : ∀ t : ℝ, 0 ≤ t → (∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂ρ) ≤
      C * ∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂σ)
local notation "s(" v ")" => (Real.sqrt ((v:ℝ≥0):ℝ))
local notation "read₀(" f ")" => (fun v : ℝ≥0 => f s(v))
local notation "price(" ρ "," f ")" => (∫ v : ℝ≥0, f s(v) ∂(ρ : ProbabilityMeasure ℝ≥0))
include pos i j ub

theorem max_polygon (n : ℕ) :
    ∃ f : ℝ → ℝ, Monotone f ∧
      (∀ k : ℕ, k ≤ n → c(n) + f t(k) = G t(k)) ∧
      (∀ s : ℝ, t(n) ≤ s → f s = s*d(n)) ∧
      Integrable read₀(f) ρ ∧ Integrable read₀(f) σ ∧ price(ρ,f) ≤ C * price(σ,f) := by
  induction n with
  | zero =>
    have nn := (chord_bounds lines pos 0).1
    refine ⟨fun s => s*d(0),fun a b l => mul_le_mul_of_nonneg_right l nn,?_,
      fun _ _ => rfl,i.mul_const _,j.mul_const _,?_⟩
    · intro k h
      simp [Nat.eq_zero_of_le_zero h]
    have m (v : ℝ≥0) : max 0 s(v) = s(v) := max_eq_right (Real.sqrt_nonneg _)
    have k := ub 0 le_rfl
    simp_rw [m] at k
    simp only [integral_mul_const]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right k nn
  | succ n ih =>
    obtain ⟨f,mono,atGrid,end₀,a,b,l⟩ := ih
    let r := d((n+1)) - d(n)
    have nr : 0 ≤ r := sub_nonneg.mpr (chord_bounds lines pos n).2.2.2
    let q := fun u : ℝ => r * max t((n+1)) u
    have m : Monotone q := fun _ _ le => mul_le_mul_of_nonneg_left (max_le_max le_rfl le) nr
    have ia : Integrable read₀(q) ρ := ((integrable_const _).sup i).const_mul _
    have ib : Integrable read₀(q) σ := ((integrable_const _).sup j).const_mul _
    have e : c((n+1)) + r * t((n+1)) = c(n) := by
      unfold r
      linarith only [chord_end (G := G) pos n]
    refine ⟨fun u => f u + q u,mono.add m,?_,?_,a.add ia,b.add ib,?_⟩
    · intro k hk
      have t : t(k) ≤ t((n+1)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) pos.le
      dsimp only [q]
      rw [max_eq_left t,add_comm (f _) _,← add_assoc,e]
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · have l : t(n) ≤ t((n+1)) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.le_succ _)) pos.le
        rw [end₀ _ l]
        exact (chord_end pos n).symm
      exact atGrid k (Nat.le_of_lt_succ lt)
    · intro s hs
      have t : t(n) ≤ t((n+1)) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ _)) pos.le
      dsimp only [q,r]
      rw [end₀ _ (t.trans hs),max_eq_right hs]
      ring
    · rw [integral_add a ia,integral_add b ib,mul_add]
      apply add_le_add l
      unfold q
      rw [integral_const_mul,integral_const_mul,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (ub _ (by positivity)) nr

end HeightGeometry.Cuts
