import DepthSplit
import PlaceSplit
import NestedIndicators

/-!
# Countably many bands with one fixed reference

Every finite sum has the expected profile. The points
converge even if their heights have no common bound.
Any common upper bound passes to the limit.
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
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
local notation "test(" p "," t "," y "," B ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • ref(B)))
open HeightGeometry
variable {B : X.M.Sub Unit} {D E G : ℕ → X.M.Sub Unit} {Y : ℕ → ℕ → X.M.Sub Unit}
    (he : ∀ i, IsDefinableFrom X.steps (E i)) (hg : ∀ i, IsDefinableFrom X.steps (G i))
    (sep : ∀ i, IsCompl (E i) (G i)) (rest : ∀ i j, i ≠ j → E j ≤ G i)
    (hy : ∀ i k, Y i k ≤ E i) (hd : ∀ i, D i ≤ E i)
    (split : ∀ i, B = D i ⊔ B ⊓ G i)
include rest hy in
theorem depth_sum (P : X → X → ℝ) (zero : ∀ x, P 0 x = 0)
    (add : ∀ i (T : ℕ → X.M.Sub Unit), (∀ k, T k ≤ G i) →
      P pt(fun k => Y i k ⊔ T k) ref(B) = P pt(Y i) ref(D i) + P pt(T) ref(B))
    (s : Finset ℕ) :
    P join(Y,s) ref(B) = ∑ i ∈ s, P pt(Y i) ref(D i) := by
  induction s using Finset.induction_on with
  | empty =>
    have bot : join(Y,∅) = 0 := by
      refine (represents_indicators _).unique Represents.zero fun k => ?_
      ext c
      rw [Finset.sup_empty,step_zero,step_indicator]
      split_ifs <;> rfl
    rw [bot,sum_empty,zero]
  | @insert i s hi ih =>
    let T := fun k => s.sup (fun j => Y j k)
    have right (k) : T k ≤ G i := Finset.sup_le fun j hj =>
      (hy j k).trans (rest i j (by rintro rfl; exact hi hj))
    have eq : join(Y,insert i s) = pt(fun k => Y i k ⊔ T k) := by
      simp only [Finset.sup_insert,T]
    rw [eq,Finset.sum_insert hi,add i T right,← ih]

include he hg sep rest hy hd split in
theorem depth_assembly {a : ℕ → ℝ} (cost : ∀ i, HeightLE pt(Y i) (a i)) :
    ∃ y : X, Tendsto (fun n => join(Y,range n)) atTop (𝓝 y) ∧
      y ∈ closure {z : X | ∃ b, HeightLE z b} ∧
      (∀ b : ℝ, (∀ n, ∑ i ∈ range n, a i ≤ b) → HeightLE y b) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ∀ t : ℝ≥0,
        Tendsto (fun n => ∑ i ∈ range n, contact v pt(Y i) ref(D i) t) atTop
          (𝓝 (contact v y ref(B) t))) ∧
      ∀ p : ℕ, 0 < p → ∀ t : ℝ≥0,
        Tendsto (fun n => ∑ i ∈ range n, test(p,t,pt(Y i),D i)) atTop
          (𝓝 test(p,t,y,B)) := by
  obtain ⟨y,lim⟩ := nested_indicators (X := X) Y
  have pay := indicator_sum_height (X := X) (Y := Y) cost
  refine ⟨y,lim,mem_closure_of_tendsto lim (Eventually.of_forall fun n => ⟨_,pay (range n)⟩),
    fun b bd => height_limit lim fun n Λ => (pay (range n) Λ).trans
      (add_le_add (bd n) le_rfl),?_,?_⟩
  · intro v t
    have l := (excess_limit v.pairing lim (t • ref(B))).const_mul v.normalizedLogNorm
    simp only [BusemannPairing.excess,one_mul] at l
    refine l.congr fun n => ?_
    exact depth_sum (X := X) (Y := Y) (B := B) (D := D) rest hy
      (fun y x => contact v y x t) (fun x => by simp [contact])
      (fun i T right => place_split (X := X) v (he i) (hg i) (sep i)
        (S := Y i) (T := T) (hy i) right (hd i) (split i) t) (range n)
  intro p hp t
  refine (excess_limit (X.divisorPairing p) lim (t • ref(B))).congr fun n => ?_
  exact depth_sum (X := X) (Y := Y) (B := B) (D := D) rest hy
    (fun y x => (X.divisorPairing p).excess y (t • x)) (fun x => by simp [BusemannPairing.excess])
    (fun i T right => fixed_reference_split (X := X) (he i) (hg i) (sep i) (hd i) (split i)
      (S := Y i) (T := T) (hy i) right hp t) (range n)

end JetGeometry
