import PrimeRow

/-!
# From measurements on single components to a full table

The first moments bound the total cost. A positive lower
bound on the weights allows a single rescaling to fit
the widths into the available dimension.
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

theorem prime_readout {ι : Type} [Countable ι] [Infinite ι]
    {f : ι → ℕ → ℝ} {b : ℝ} (zero : ∀ p, f p 0 = 0)
    (mono : ∀ p, Monotone (f p)) (anti : ∀ p, Antitone (Δ_[1] (f p)))
    (bd : ∀ (s : Finset ι) (n : ℕ), ∑ p ∈ s, f p n ≤ b)
    {ε : ℝ} (pos : 0 < ε) {ν : ι → ℝ} {c : ℝ} (hc : 0 < c) (low : ∀ p, c ≤ ν p)
    (keep : X → Prop) (P : ι → X → ℕ → ℝ)
    (scale : ∀ p (r : ℝ≥0) y n, P p (r • y) n = r * P p y n)
    (place : ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∀ k, ∑ j ∈ range k, w j < ε) →
      ∀ (p : ℕ → ι) (a : ℕ → ℝ≥0),
      ∃ (y : X) (g : ι → ℕ → ℕ → ℝ), keep y ∧
        (∀ j n, g (p j) j n = (min (n:ℝ≥0) (a j) : ℝ≥0) * ν (p j) * w j) ∧
        (∀ j q, q ≠ p j → ∀ n, g q j n = 0) ∧
        (∀ l : ℝ, (∀ k, ∑ j ∈ range k, (a j:ℝ) * ν (p j) * w j ≤ l) → HeightLE y l) ∧
        ∀ q n, Tendsto (fun k => ∑ j ∈ range k, g q j n) atTop (𝓝 (P q y n))) :
    ∃ (r : ℝ≥0) (y : X), 0 < r ∧ keep y ∧ HeightLE y (b / (r:ℝ)) ∧
      ∀ q n, P q (r • y) n = f q n := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (ι × ℕ)) := nonempty_equiv_of_countable
  obtain ⟨r,w,hr,hw,fit,pay⟩ := prime_widths zero mono anti bd pos hc low
  have widths (n : ℕ) : ∑ j ∈ range n, w (e j) < ε := by
    have ok := fit ((range n).map e.toEmbedding)
    rw [sum_map] at ok
    exact ok
  obtain ⟨y,g,good,val,off,upper,lim⟩ := place (fun j => w (e j)) (fun _ => hw _) widths
    (fun j => (e j).1) (fun j => ((e j).2 + 1 : ℕ))
  have rpos := NNReal.coe_pos.mpr hr
  refine ⟨r,y,hr,good,upper _ (fun k => ?_),?_⟩
  · exact (le_div_iff₀ rpos).mpr (by rw [mul_comm]; exact prime_tally zero mono anti bd pay e k)
  intro q n
  let v := fun j => (r:ℝ) * g q j n
  have same (i : ℕ) : v (e.symm (q,i)) =
      (↑(min (i+1) n) : ℝ) * Depth.mass (f q) i := by
    have h := val (e.symm (q,i)) n
    rw [Equiv.apply_symm_apply] at h
    have key : (r:ℝ) * ν q * w (q,i) = Depth.mass (f q) i := pay (q,i)
    refine (congrArg (fun t => (r:ℝ) * t) h).trans ?_
    have ident : (↑(min (n:ℝ≥0) ((i+1:ℕ):ℝ≥0)) : ℝ) = ↑(min (i+1) n) := by
      rw [min_comm,← Nat.cast_min,NNReal.coe_natCast]
    rw [ident,← key]
    ring
  have other (j : ℕ) (ne : (e j).1 ≠ q) : v j = 0 :=
    mul_eq_zero_of_right _ (off j q ne.symm n)
  rw [scale]
  refine tendsto_nhds_unique (((lim q n).const_mul (r:ℝ)).congr fun k => ?_)
    (prime_row zero mono anti bd e q n v same other)
  exact mul_sum _ _ _

end JetGeometry
