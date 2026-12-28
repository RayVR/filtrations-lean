import IntegralHeight
import PowerSumRate

/-!
# Absolute Weil height from indices of principal ideals

The probe is the same at all infinite places. Their
dominant coordinates can be different. The logarithm of
the norm adds the estimates over the infinite places.
-/

noncomputable section
open NumberField Real Module Filter Function Topology

namespace HeightGeometry.Powers
variable {L : Type} [Field L] [NumberField L]
  {ι : Type} [Fintype ι] (x : ι → 𝓞 L)

theorem probe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ι → R) (n : ℕ) : f (probe a n) = probe (f ∘ a) n := by
  simp only [probe,map_sum,map_mul,map_natCast,map_pow,Function.comp_apply]

omit [NumberField L] in
theorem at_place (hx : x ≠ 0) (v : InfinitePlace L) :
    (∀ᶠ n : ℕ in atTop, probe x n ≠ 0) ∧
    Tendsto (fun n : ℕ => log (v ((probe x n : 𝓞 L) : L)) / n) atTop (𝓝 (log (⨆ i, v (x i)))) := by
  have _ : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  let f : (𝓞 L) →+* ℂ := v.embedding.comp (algebraMap (𝓞 L) L)
  have value (a : 𝓞 L) : ‖f a‖ = v a := v.norm_embedding_eq a
  have pos : 0 < ⨆ i, ‖(f ∘ x) i‖ := by
    simp only [Function.comp_apply,value]
    exact v.val.iSup_apply_pos (lift_ne x hx)
  obtain ⟨nz,lim⟩ := complex_rate (f ∘ x) pos
  simp only [← probe_map] at nz lim
  simp only [Function.comp_apply,value] at lim
  exact ⟨nz.mono (fun _ e z => e (by rw [z,map_zero])),lim⟩

theorem eventual_ne (hx : x ≠ 0) : ∀ᶠ n : ℕ in atTop, probe x n ≠ 0 :=
  (at_place x hx (Classical.choice inferInstance)).1

theorem arch_rate (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => log (Ideal.absNorm (Ideal.span {probe x n})) / n) atTop
      (𝓝 (∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ i, v (x i)))) := by
  have each (v : InfinitePlace L) (_ : v ∈ Finset.univ) :=
    ((at_place x hx v).2.const_mul (v.mult:ℝ))
  refine (tendsto_finsetSum _ each).congr' ?_
  filter_upwards [eventual_ne x hx] with n h
  rw [principal_log _ h,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc ..).symm

theorem height_rate (hx : x ≠ 0) :
    Tendsto (fun n : ℕ =>
      (log (Ideal.absNorm (Ideal.span {probe x n})) / n -
       log (Ideal.absNorm (Ideal.span (Set.range x)))) / (finrank ℚ L : ℝ))
      atTop (𝓝 (absLogHeight (liftTuple x))) := by
  rw [decomposition x hx]
  exact ((arch_rate x hx).sub_const _).div_const _

end HeightGeometry.Powers
