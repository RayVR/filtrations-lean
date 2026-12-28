import SignSplitting
import SignedLevels

/-!
# The same inequality for absolute differences

The squared jump between two binary values counts
a separated pair. The set of separating thresholds
has length equal to the absolute difference.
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
open Set MeasureTheory Bases

theorem cut_integral (a b : ℝ) :
    Integrable (fun u => (jump a u - jump b u)^2) ∧
      (∫ u, (jump a u - jump b u)^2) = |a-b| := by
  have eq : (fun u => (jump a u - jump b u)^2) =
      (Ico (min a b) (max a b)).indicator (1 : ℝ → ℝ) := by
    ext u
    simp only [jump,indicator,mem_Ico,Pi.one_apply,min_le_iff,lt_max_iff]
    split_ifs <;> first | norm_num1; done | grind
  rw [eq,integral_indicator_one measurableSet_Ico,Real.volume_real_Ico]
  refine ⟨(integrableOn_const (by simp) (by simp)).integrable_indicator measurableSet_Ico,?_⟩
  rcases le_total a b with l|l
  · rw [min_eq_left l,max_eq_right l,max_eq_left (sub_nonneg.mpr l),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
  rw [min_eq_right l,max_eq_left l,max_eq_left (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr l)]

def distanceSum (f : G → ℝ) (a : G) := ∑ x, |f (x+a) - f x|

theorem level_energy (f : G → ℝ) :
    Integrable (fun u => energy (fun x => jump (f x) u) t) ∧
      (∫ u, energy (fun x => jump (f x) u) t) = distanceSum f t := by
  have i (x) (_ : x ∈ Finset.univ) := (cut_integral (f (x+t)) (f x)).1
  refine ⟨integrable_finsetSum _ i,?_⟩
  unfold energy distanceSum
  rw [integral_finsetSum _ i]
  exact Finset.sum_congr rfl fun _ _ => (cut_integral _ _).2

include add₁ add₂ gen two in
theorem scalar_bound (f : G → ℝ) :
    (Fintype.card U:ℝ) * Fintype.card V * distanceSum f t ≤
      4 * ∑ u, ∑ v, distanceSum f (r u v) := by
  let g := fun a x => jump (f x) a
  let R := fun u v a => energy (g a) (r u v)
  have ir (u v) (_ : v ∈ Finset.univ) : Integrable (R u v) := (level_energy (r u v) f).1
  have j (u) (_ : u ∈ Finset.univ) := integrable_finsetSum _ (ir u)
  have l := integral_mono ((level_energy t f).1.const_mul ((Fintype.card U:ℝ)*Fintype.card V))
    ((integrable_finsetSum _ j).const_mul 4) (fun a => translation_energy r t add₁ add₂ gen two (g a))
  rw [integral_const_mul,integral_const_mul,(level_energy t f).2,integral_finsetSum _ j] at l
  simp only [fun u => integral_finsetSum _ (ir u)] at l
  simp only [R,g,fun u v => (level_energy (r u v) f).2] at l
  exact l

end HeightGeometry.CutMetric
