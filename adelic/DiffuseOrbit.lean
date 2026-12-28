import DiffuseRates
import DivisorRecovery
import PrimeWeights

/-!
# A countable list misses every possible height change

Prescribe the weights and the moving divisors first.
The same starting weight and the same reference work
for every height, including a weight outside the closure
of all finite heights. All the selected pairings remain
unchanged on the entire cone. For each new weight a
single further divisor certifies the exact bound.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField ValuedModule RankModule MetricLattice
  RealFiltration CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

theorem diffuse_height_orbit (P : ℕ → X) (M : ℕ → ℕ → ℕ)
    (hm : ∀ i k, 0 < M i k)
    (large : ∀ i, Tendsto (fun k => Real.log (M i k)) U atTop) :
    let keeps (e : X ≃ X) (m : ℕ → ℕ) := ∀ y x : X,
      (movingDivisor X m).pair (e y) (e x) = (movingDivisor X m).pair y x
    let pass (y d : X) (b : ℝ) (m : ℕ → ℕ) :=
      (1-heightShare m) * (movingDivisor X m).excess y d ≤ heightShare m * b
    let good (x d : X) (e : X ≃ X) := PreservesPrimeData X P e ∧ e d = d ∧
      (∀ i, keeps e (M i)) ∧
      (∀ p b : ℕ → ℕ, (∀ k, (p k).Prime) →
        (∃ a : ℝ, 0 < a ∧ ∀ᶠ k in U, a * H(k) ≤ Real.log (p k ^ b k : ℕ)) →
        keeps e (fun k => p k ^ b k)) ∧
      (∀ c : ℝ, HeightLE (e x) c ↔ ∀ m : ℕ → ℕ, (∀ k, 0 < m k) → pass (e x) d c m)
    ∃ x d : X, HeightLE x 0 ∧ HeightLE d 0 ∧
      (∀ (y : X) (c : ℝ), HeightLE y c → ∀ m : ℕ → ℕ, (∀ k, 0 < m k) → pass y d c m) ∧
      (∀ a : ℝ, 0 ≤ a → ∃ e : X ≃ X, good x d e ∧ (∀ c, HeightLE (e x) c ↔ a ≤ c) ∧
        ∃ m : ℕ → ℕ, (∀ k, 0 < m k) ∧ ∀ c : ℝ, pass (e x) d c m ↔ a ≤ c) ∧
      ∃ e : X ≃ X, good x d e ∧ e x ∉ closure {y : X | ∃ c, HeightLE y c} ∧
        ∃ m : ℕ → ℕ, (∀ k, 0 < m k) ∧ ∀ c : ℝ, ¬pass (e x) d c m := by
  intro keeps pass good
  obtain ⟨A,C,D,ha,hc,hd,g,diff,h,fix,_⟩ := independent_split X
  obtain ⟨σ,orig,marked⟩ := copy_weights X 1 P
  let ρ := relabelEquiv X σ
  let x := ρ.symm (ofConst U (indicator C))
  let d := ρ.symm (ofConst U (indicator D))
  let width := dim C - dim (C ⊓ D)
  have pos : 0 < width := interval_width h g diff
  have start : HeightLE x 0 := (relabel_inverse_height X σ _ 0).mpr (indicator_zero_height hc)
  have anchor : HeightLE d 0 := (relabel_inverse_height X σ _ 0).mpr (indicator_zero_height hd)
  have all (y : X) (c : ℝ) (hy : HeightLE y c) (m : ℕ → ℕ) (mp : ∀ k, 0 < m k) :
      pass y d c m := divisor_test hd m mp σ hy
  have realize (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
      (cong : ∀ k, ∃ q : ℕ, n k = 1 + k.factorial * q)
      (miss : ∀ i, Tendsto (fun k => Real.log (Nat.gcd (M i k) (n k)) / Real.log (M i k)) U (𝓝 0))
      (thin : ∀ p b : ℕ → ℕ, (∀ k, (p k).Prime) →
        Tendsto (fun k => Real.log (Nat.gcd (p k ^ b k) (n k)) / H(k)) U (𝓝 0)) :
      ∃ e : X ≃ X, good x d e ∧
        (∀ c, HeightLE (e x) c ↔ pass (e x) d c n) ∧
        (∀ c, pass (e x) d c n ↔ (1-heightShare n) * width ≤ heightShare n * c) ∧
        (heightShare n = 0 → e x ∉ closure {y : X | ∃ c, HeightLE y c}) := by
    let t := fun k => (n k : F)
    have ht (k) : t k ≠ 0 := Nat.cast_ne_zero.mpr (hn k).ne'
    have prog : ∃ q : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (q k : F) := by
      choose q eq using cong
      exact ⟨q,fun k => by simp only [t,eq k,Nat.cast_add,Nat.cast_mul,Nat.cast_one]⟩
    have same := prime_weights X h σ t ht ha hd prog P fix orig marked
    refine ⟨_,⟨same,fixed_anchor hd h n hn σ,fun i =>
        moving_symmetry ha hd h n hn (M i) (hm i) (large i) σ (miss i),?_,
        divisor_recovery ha hc hd h g n hn σ diff⟩,?_,?_,
      zero_share_outside ha hc hd h g n hn σ diff⟩
    · intro p b hp big
      let m := fun k => p k ^ b k
      have mp : ∀ k, 0 < m k := fun k => pow_pos (hp k).pos _
      obtain ⟨lim,low⟩ := comparable_probe m big
      exact moving_symmetry ha hd h n hn m mp lim σ (low n mp (thin p b hp))
    · intro c
      unfold pass
      rw [sharp_divisor ha hc hd h g n hn σ]
      exact height_share_iff ha hc hd h g n hn σ diff c
    intro c
    unfold pass
    rw [sharp_divisor ha hc hd h g n hn σ]
  refine ⟨x,d,start,anchor,all,?_,?_⟩
  · intro a nonneg
    have nonneg' := div_nonneg nonneg pos.le
    obtain ⟨n,hn,cong,miss,thin,rate⟩ := diffuse_finite M hm nonneg'
    obtain ⟨e,he,cost,sharp,_⟩ := realize n hn cong miss thin
    have cert (c : ℝ) : pass (e x) d c n ↔ a ≤ c := by
      rw [sharp,share_rate n rate nonneg']
      have den : 0 < 1 + a/width := by positivity
      field_simp
      constructor <;> intro hle <;> linarith
    exact ⟨e,he,fun c => (cost c).trans (cert c),n,hn,cert⟩
  obtain ⟨n,hn,cong,miss,thin,rate⟩ := diffuse_infinite M hm
  obtain ⟨e,he,_,sharp,far⟩ := realize n hn cong miss thin
  have zero := share_infinite n rate
  refine ⟨e,he,far zero,n,hn,fun c => ?_⟩
  rw [sharp,zero,sub_zero,one_mul,zero_mul]
  exact pos.not_ge

end JetGeometry
