import PrimeReadout

/-!
# Exact simultaneous prescription at the rational primes

One point of height zero serves as reference for all
rational primes. The single-curve conditions apply at each
prime. The only joint condition is the common height bound.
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
local notation "R(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X ((p : Nat.Primes) : ℕ)) y
    ((t : ℝ≥0) • d))

theorem prime_conditions {f : Nat.Primes → ℕ → ℝ} {b : ℝ} {y d : X}
    (hd : HeightLE d 0) (hy : HeightLE y b)
    (same : ∀ p (n : ℕ), R(p,y,d,n) = f p n) :
    (∀ p, f p 0 = 0) ∧ (∀ p, Monotone (f p)) ∧ (∀ p, Antitone (Δ_[1] (f p))) ∧
      ∀ (s : Finset Nat.Primes) (n : ℕ), ∑ p ∈ s, f p n ≤ b := by
  have shape (p : Nat.Primes) :
      f p 0 = 0 ∧ Monotone (f p) ∧ Antitone (Δ_[1] (f p)) := by
    have h := sample_conditions (y := y) (d := d) (subset_closure ⟨b,hy⟩)
      (subset_closure ⟨0,hd⟩) ((p:ℕ) : 𝓞 F)
    rw [← funext (same p)]
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  refine ⟨fun p => (shape p).1,fun p => (shape p).2.1,fun p => (shape p).2.2,?_⟩
  intro s n
  exact (sum_congr rfl (fun p _ => (same p n).symm)).trans_le (prime_budget hy hd s (fun _ => n))

variable (X) in
theorem simultaneous_samples :
    ∃ d : X, HeightLE d 0 ∧ ∀ (f : Nat.Primes → ℕ → ℝ) (b : ℝ),
      (∃ y : X, HeightLE y b ∧ ∀ p (n : ℕ), R(p,y,d,n) = f p n) ↔
      (∀ p, f p 0 = 0) ∧ (∀ p, Monotone (f p)) ∧ (∀ p, Antitone (Δ_[1] (f p))) ∧
      ∀ (s : Finset Nat.Primes) (n : ℕ), ∑ p ∈ s, f p n ≤ b := by
  obtain ⟨ε,d,pos,hd,place⟩ := depth_family X
  refine ⟨d,hd,?_⟩
  intro f b
  constructor
  · rintro ⟨y,hy,same⟩
    exact prime_conditions hd hy same
  rintro ⟨zero,mono,anti,bd⟩
  have low (p : Nat.Primes) : Real.log 2 ≤ Real.log (p:ℕ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)
  suffices h : ∃ (r : ℝ≥0) (y : X), 0 < r ∧ y ∈ closure {z : X | ∃ b, HeightLE z b} ∧
      HeightLE y (b / (r:ℝ)) ∧ ∀ p (n : ℕ), R(p,r • y,d,n) = f p n by
    obtain ⟨r,y,hr,_,hy,eq⟩ := h
    refine ⟨r • y,?_,eq⟩
    simpa only [mul_zero,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne'] using hy.smul r
  refine prime_readout (X := X) (ν := fun p : Nat.Primes => Real.log (p:ℕ)) zero mono anti bd
    pos (Real.log_pos (by norm_num)) low (fun y => y ∈ closure {z : X | ∃ b, HeightLE z b})
    (fun q y n => R(q,y,d,n))
    (fun _ r y _ => excess_scale _ r y _) ?_
  intro w hw fit p a
  obtain ⟨y,z,x,mem,hx,hz,read,upper,lim⟩ := place w hw fit
    (fun j => (p j : ℕ)) (fun j => (p j).property.pos) a
  refine ⟨y,fun q j n => R(q,z j,x j,n),mem,fun j n => read j n,?_,upper,
    fun q n => lim q q.property.pos n⟩
  intro j q ne n
  have full := read j (a j)
  rw [min_self] at full
  exact prime_isolated (X := X) (p := p j) (q := q) (hz j) (hx j) full ne n

end JetGeometry
