import DepthAssembly
import IndependentPencils

/-!
# Prescribed depths with optimal height

A single reference works for every choice of widths,
depths and rational base. The countable sum of costs
can diverge. Integer samples already give every lower
bound on the height of the constructed point.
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
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)
local notation "resp(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • d))

theorem reference_bound {y d : X} {b : ℝ} (hy : HeightLE y b) (hd : HeightLE d 0)
    (p : ℕ) (t : ℝ≥0) : resp(p,y,d,t) ≤ b :=
  HeightGeometry.divisor_bound hy (by simpa using hd.smul t) p

theorem clipped_lower {f : ℝ≥0 → ℝ} {w : ℕ → ℝ} {a : ℕ → ℝ≥0} {p : ℕ}
    (hw : ∀ i, 0 ≤ w i)
    (lim : ∀ t : ℝ≥0, Tendsto (fun n =>
      ∑ i ∈ range n, (min t (a i) : ℝ≥0) * Real.log p * w i) atTop (𝓝 (f t)))
    {b : ℝ} (bound : ∀ n : ℕ, f n ≤ b) (n : ℕ) :
    ∑ i ∈ range n, (a i : ℝ) * Real.log p * w i ≤ b := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((range n).sup a)
  refine le_trans (ge_of_tendsto (lim m) ?_) (bound m)
  filter_upwards [eventually_ge_atTop n] with l hl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hl) ?_)
  · refine sum_le_sum fun i hi => ?_
    rw [min_eq_right ((Finset.le_sup hi).trans hm)]
  exact fun i _ _ => mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.log_natCast_nonneg p))
    (hw i)

variable (X) in
theorem depth_family :
    ∃ (ε : ℝ) (d : X), 0 < ε ∧ HeightLE d 0 ∧
    ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∀ n, ∑ i ∈ range n, w i < ε) →
    ∀ p : ℕ → ℕ, (∀ i, 0 < p i) → ∀ a : ℕ → ℝ≥0,
    ∃ (y : X) (z x : ℕ → X), y ∈ closure {z : X | ∃ b, HeightLE z b} ∧
      (∀ i, HeightLE (x i) 0) ∧
      (∀ i, HeightLE (z i) ((a i : ℝ) * Real.log (p i) * w i)) ∧
      (∀ i (t : ℝ≥0), resp(p i,z i,x i,t) = (min t (a i) : ℝ≥0) * Real.log (p i) * w i) ∧
      (∀ b : ℝ, (∀ n, ∑ i ∈ range n, (a i : ℝ) * Real.log (p i) * w i ≤ b) → HeightLE y b) ∧
      ∀ q : ℕ, 0 < q → ∀ t : ℝ≥0, Tendsto (fun n => ∑ i ∈ range n, resp(q,z i,x i,t)) atTop
        (𝓝 resp(q,y,d,t)) := by
  obtain ⟨ε,B,pos,hb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pencils⟩ := independent_pencils X
  have free := indicator_zero_height (X := X) hb
  refine ⟨ε,(ofConst U (indicator B) : X),pos,free,?_⟩
  intro w hw bd p hp a
  obtain ⟨A,C,D,E,G,he,hg,sep,rest,_,ha,hc,hd,h,g,sub,split,width⟩ := pencils w hw bd
  have each (i : ℕ) := depth_cell (X := X) (hp i) (ha i) (hc i) (hd i) (h i) (g i) (a i)
  simp only [width] at each
  choose Y le cost val using each
  obtain ⟨y,_,mem,upper,_,plies⟩ := depth_assembly (X := X) (Y := Y) he hg sep rest
    (fun i k => (le i k).trans (sub i)) (fun i => le_sup_right.trans (sub i)) split cost
  exact ⟨y,fun i => pt(Y i),fun i => (ofConst U (indicator (D i)) : X),mem,
    fun i => indicator_zero_height (hd i),cost,val,upper,plies⟩

variable (X) in
theorem atomic_depths :
    ∃ (ε : ℝ) (d : X), 0 < ε ∧ HeightLE d 0 ∧
    ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∀ n, ∑ i ∈ range n, w i < ε) →
    ∀ p : ℕ, 0 < p → ∀ a : ℕ → ℝ≥0,
    ∃ y : X, y ∈ closure {z : X | ∃ b, HeightLE z b} ∧
      (∀ t : ℝ≥0, Tendsto (fun n =>
        ∑ i ∈ range n, (min t (a i) : ℝ≥0) * Real.log p * w i) atTop
          (𝓝 resp(p,y,d,t))) ∧
      (∀ b : ℝ, HeightLE y b ↔ ∀ n, ∑ i ∈ range n, (a i : ℝ) * Real.log p * w i ≤ b) ∧
      ∀ b : ℝ, HeightLE y b ↔ ∀ n : ℕ, resp(p,y,d,n) ≤ b := by
  obtain ⟨ε,d,pos,free,place⟩ := depth_family X
  refine ⟨ε,d,pos,free,?_⟩
  intro w hw bd p hp a
  obtain ⟨y,z,x,mem,_,_,val,upper,plies⟩ := place w hw bd (fun _ => p) (fun _ => hp) a
  have lim (t : ℝ≥0) : Tendsto (fun n =>
      ∑ i ∈ range n, (min t (a i) : ℝ≥0) * Real.log p * w i) atTop (𝓝 resp(p,y,d,t)) := by
    refine (plies p hp t).congr fun n => ?_
    exact sum_congr rfl fun i _ => val i t
  have low {b : ℝ} (hy : HeightLE y b) (n : ℕ) : resp(p,y,d,n) ≤ b :=
    reference_bound hy free p n
  have lower {b : ℝ} (bound : ∀ n : ℕ, resp(p,y,d,n) ≤ b) :=
    clipped_lower (f := fun t => resp(p,y,d,t)) hw lim bound
  exact ⟨y,mem,lim,fun b => ⟨fun hy => lower (low hy),upper b⟩,
    fun b => ⟨low,fun test => upper b (lower test)⟩⟩

end JetGeometry
