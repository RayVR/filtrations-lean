import PrimeMass

/-!
# Extract a single row of a prime and depth distribution

Enumerate the pairs in any order. Restrict the sum to
the terms for one prime. The drops of the increments
then recover exactly the prescribed samples at that prime.
-/

noncomputable section
open Filter Topology Finset
open scoped fwdDiff NNReal
namespace JetGeometry

variable {ι : Type} {f : ι → ℕ → ℝ} {b : ℝ}
    (zero : ∀ p, f p 0 = 0) (mono : ∀ p, Monotone (f p))
    (anti : ∀ p, Antitone (Δ_[1] (f p)))
    (bd : ∀ (s : Finset ι) (n : ℕ), ∑ p ∈ s, f p n ≤ b)
variable {ν : ι → ℝ} {r : ℝ≥0} {w : ι × ℕ → ℝ}
    (pay : ∀ j, (r:ℝ) * ν j.1 * w j = Depth.mass (f j.1) j.2)
    (e : ℕ ≃ (ι × ℕ))

include zero mono anti bd in
theorem prime_row (q : ι) (n : ℕ) (v : ℕ → ℝ)
    (same : ∀ i, v (e.symm (q,i)) = (↑(min (i+1) n) : ℝ) * Depth.mass (f q) i)
    (other : ∀ j, (e j).1 ≠ q → v j = 0) :
    Tendsto (fun k => ∑ j ∈ range k, v j) atTop (𝓝 (f q n)) := by
  have cap (k : ℕ) : f q k ≤ b := by simpa using bd {q} k
  have hs := Depth.clipped (zero q) (mono q) (anti q) n
  rw [Depth.residual_zero (zero q) (mono q) ⟨b,Set.forall_mem_range.mpr cap⟩,
    mul_zero,sub_zero] at hs
  let g := fun i : ℕ => e.symm (q,i)
  have inj : Function.Injective g := by
    intro i j h
    exact (Prod.mk.inj (e.symm.injective h)).2
  have support (j) (hj : j ∉ Set.range g) : v j = 0 := by
    apply other
    intro eq
    apply hj
    refine ⟨(e j).2,?_⟩
    unfold g
    rw [← eq,Prod.mk.eta,Equiv.symm_apply_apply]
  exact ((inj.hasSum_iff support).mp (hs.congr_fun same)).tendsto_sum_nat

include zero mono anti bd pay in
theorem prime_tally (k : ℕ) :
    (r:ℝ) * (∑ j ∈ range k, (((e j).2 + 1 : ℕ) : ℝ) *
      ν (e j).1 * w (e j)) ≤ b := by
  have h := prime_mass_bound zero mono anti bd ((range k).map e.toEmbedding)
  rw [sum_map] at h
  rw [mul_sum]
  refine le_trans (sum_le_sum fun j _ => le_of_eq ?_) h
  change (r : ℝ) * _ = (((e j).2:ℝ) + 1) * Depth.mass (f (e j).1) (e j).2
  rw [← pay (e j),Nat.cast_succ]
  ring

end JetGeometry
