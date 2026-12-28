import CubeMean

/-!
# A parity equation with two constant columns and a cube

The two extra scores are opposite. The remaining columns
realize every choice of signs on n independent coordinates.
-/

noncomputable section
open NumberField MeasureTheory ProbabilityTheory Discrete Gaussian Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
local notation "Sites" => (Site → ℝ)
local notation "law₀" => SiteLaw.law
local notation "bit(" i ")" => ((2,(i:ℕ)) : Site)
local notation "q₀" => (SiteLaw.weight bit(0))
local notation "γ₀" => (gaussianReal 0 q₀)
local notation "m₀" => (∫ z : ℝ, |z| ∂γ₀)
local notation "X(" i ")" => (fun ω : Sites => |ω bit(i)|)
local notation "a₀(" n "," ω ")" => ((n:ℝ)⁻¹ * ∑ i : Fin n, |ω bit(Fin.val i)|)
local notation "a₁(" n ")" => (fun ω : Sites => a₀(n,ω))
local notation "err(" n ")" => (Real.sqrt (((q₀:ℝ)-m₀^2)/(n:ℝ)))

local notation "W" => ((Site →₀ ℝ) × ℝ)
local notation "cells(" n ")" => (Bool ⊕ (Fin n → Bool))
local notation "sign₀(" b ")" => (cond b (1:ℝ) (-1))
variable (n : ℕ) (t : ℝ)

/-- Two endpoints together with all the vertices of a scaled cube. -/
def cubeScores : cells(n) → W
  | .inl b => (0,sign₀(b)*(m₀*t))
  | .inr w => ((n:ℝ)⁻¹ • ∑ i : Fin n, Finsupp.single bit(i.val) sign₀(w i),0)

local notation "price(" ω "," j ")" => (SiteLaw.score ω (cubeScores n t j))

theorem cube_sign (ω : Sites) (w : Fin n → Bool) :
    price(ω,(.inr w)) = (n:ℝ)⁻¹ * ∑ i : Fin n, sign₀(w i) * ω bit(i.val) := by
  simp [cubeScores,SiteLaw.score]

theorem cube_extremes (ω : Sites) :
    (∀ w, |price(ω,(.inr w))| ≤ a₀(n,ω)) ∧
    (∃ w, price(ω,(.inr w)) = a₀(n,ω)) ∧
    (∃ w, price(ω,(.inr w)) = -a₀(n,ω)) := by
  simp_rw [cube_sign]
  refine ⟨fun w => ?_,⟨fun i => decide (0 ≤ ω bit(i.val)),?_⟩,
    ⟨fun i => decide (ω bit(i.val) ≤ 0),?_⟩⟩
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    cases w i <;> simp
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ ω bit(i.val)
    · simp [h,abs_of_nonneg h]
    simp [h,abs_of_neg (not_le.mp h)]
  rw [← mul_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ω bit(i.val) ≤ 0
  · simp [h,abs_of_nonpos h]
  simp [h,abs_of_pos (not_le.mp h)]

theorem cube_range (ht : 0 ≤ t) (ω : Sites) :
    scoreRange (cubeScores n t) ω = 2*max (m₀*t) a₀(n,ω) := by
  let f := fun i : cells(n) => price(ω,i)
  let M := max (m₀*t) a₀(n,ω)
  have tp : 0 ≤ m₀*t := mul_nonneg binary_abs.2.le ht
  obtain ⟨upper,⟨w,high⟩,⟨u,low⟩⟩ := cube_extremes n t ω
  have p : f (.inl true) = m₀*t := by simp [f,cubeScores,SiteLaw.score]
  have q : f (.inl false) = -(m₀*t) := by simp [f,cubeScores,SiteLaw.score]
  have bound : ∀ i, |f i| ≤ M := by
    rintro (b|w)
    · cases b
      · rw [q,abs_neg,abs_of_nonneg tp]
        exact le_max_left _ _
      rw [p,abs_of_nonneg tp]
      exact le_max_left _ _
    exact (upper w).trans (le_max_right _ _)
  have s : Finset.univ.sup' Finset.univ_nonempty f = M := by
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ => (abs_le.mp (bound i)).2)
      (max_le ?_ ?_)
    · exact p.symm.le.trans (Finset.le_sup' f (Finset.mem_univ _))
    exact high.symm.le.trans (Finset.le_sup' f (Finset.mem_univ _))
  have l : Finset.univ.inf' Finset.univ_nonempty f = -M := by
    refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun i _ => (abs_le.mp (bound i)).1)
    rw [show -M = min (-(m₀*t)) (-a₀(n,ω)) by exact neg_sup _ _]
    exact le_min ((Finset.inf'_le f (Finset.mem_univ _)).trans q.le)
      ((Finset.inf'_le f (Finset.mem_univ _)).trans low.le)
  change Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f = 2*M
  rw [s,l]
  ring

end HeightGeometry.Cuts
