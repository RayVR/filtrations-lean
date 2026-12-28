import AtScale
import Bridge

/-!
# Height on a chain of subspaces

For filtrations with jumps on one common finite grid,
the closed height is the sum of the heights of the layers.
An arbitrary sequence of subspaces can define each layer.
The representatives need not be definable.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset RealFiltration ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {q : ℕ → ℝ≥0} {x y : X} {a b : ℝ}
  {w : ℕ → X.M.Filtration} {R : ℕ}

open Multiplicity (represents_indicators)
local notation "U" => (hyperfilter ℕ)
local notation "C(" r ")" => (ofConst U (RealFiltration.const r) : X)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : X)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : X)

theorem const_at_zero (q : ℕ → ℝ≥0) (X : FiltrationCone F) :
    At q (0 : X) 0 := by
  have approx : IsDefinableApproximation 0 (0 : X) 0 :=
    ⟨⟨fun _ => .zero,by simpa using Represents.zero⟩,fun _ => stepsIn_zero .top .bot⟩
  exact of_mem ⟨0,0,approx,.of_forall fun k => by simp [cost,AdelicModel.height_zero]⟩

theorem shift_at_iff (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop) (r : ℝ) :
    At q (x.shift r) a ↔ At q x a := by
  refine ⟨fun h => ?_,fun h => h.shift hq large _⟩
  have back : (x.shift r).shift (-r) = x :=
    ((x.represents_out.shift _).shift _).unique x.represents_out fun _ => by
      rw [shift_shift,add_neg_cancel,RealFiltration.shift_zero]
  exact back ▸ h.shift hq large (-r)

theorem constant_at (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)
    (r : ℝ) : At q C(r) 0 := by
  have eq : (0 : X).shift r = C(r) :=
    (Represents.zero.shift _).unique (Represents.const _) (fun _ => rfl)
  rw [← eq]
  exact (const_at_zero q X).shift hq large _

theorem split_at (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop) (r : ℝ) :
    At q x a ↔ ∃ b c : ℝ, At q (x ⊓ C(r)) b ∧ At q (x ⊔ C(r)) c ∧ b+c ≤ a := by
  constructor
  · intro h
    obtain ⟨b,c,hb,hc,e⟩ := exchange hq large ∅ 0 h (constant_at (X := X) hq large r)
    exact ⟨b,c,hb,hc,(by simpa [submodularGap,test] using e.le)⟩
  rintro ⟨b,c,hb,hc,le⟩
  have m : At q (x.shift r) (b+c) := by
    simpa [test,same_sum,Ultralimit.shift] using sum hq large ∅ 0 hb hc
  exact ((shift_at_iff hq large r).mp m).mono le

private theorem one_layer {L : Type*} [CompleteMetricLattice L] {v : RealFiltration L}
    (hv : v.HasIntegerJumps R) (j : ℕ) :
    let r : ℝ := j - (R : ℝ)
    (v ⊓ const (r+1)) ⊔ const r = (indicator (v.step (r+1))).shift r := by
  intro r
  ext t
  rw [step_shift,step_indicator,step_sup,step_inf,step_const,step_const]
  by_cases lo : t ≤ r
  · simp [lo,sub_nonpos.mpr lo]
  by_cases hi : t ≤ r+1
  · have ceil : (⌈t⌉ : ℝ) = r+1 := by
      have eq : ⌈t⌉ = (j : ℤ) - R + 1 := Int.ceil_eq_iff.mpr (by
        push_cast
        unfold r at *
        constructor <;> linarith)
      rw [eq]
      push_cast
      rfl
    have eq : v.step (r+1) = v.step t := ceil ▸ hv.step_ceil t
    simp [lo,hi,eq,
      show ¬ t-r ≤ 0 from by linarith,show t-r ≤ 1 from by linarith]
  simp [lo,hi,show ¬ t-r ≤ 0 from by linarith,show ¬ t-r ≤ 1 from by linarith]

theorem clip_last (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R) (j : ℕ) :
    let r : ℝ := j - (R : ℝ)
    (x ⊓ C(r+1)) ⊔ C(r) = (level(w,R,j)).shift r := by
  intro r
  apply ((rep.inf (Represents.const _)).sup (Represents.const _)).unique
    ((represents_indicators _).shift _)
  intro k
  rw [one_layer (hw k) j]
  rw [show (j:ℝ) - R + 1 = j + 1 - R by ring]

theorem layer_prefix (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)
    (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R) (n : ℕ) :
    At q (x ⊓ C((n:ℝ) - R)) a ↔
      ∃ b : ℕ → ℝ, (∀ i ∈ range n, At q level(w,R,i) (b i)) ∧ (∑ i ∈ range n, b i) ≤ a := by
  induction n generalizing a with
  | zero =>
    have lo : C((0:ℝ) - R) ≤ x := by
      rw [zero_sub]
      exact (Represents.const _).le rep fun k => (hw k).isBounded.1
    rw [Nat.cast_zero,inf_eq_right.mpr lo]
    exact ⟨fun h => ⟨0,by simp,by simpa using nonneg hq large h⟩,
      fun ⟨_,_,le⟩ => (constant_at (X := X) hq large _).mono (by simpa using le)⟩
  | succ n ih =>
    let r : ℝ := n - (R:ℝ)
    have lt : C(r) ≤ C(r+1) := (Represents.const _).le (.const _) fun _ =>
      const_mono (le_add_of_nonneg_right zero_le_one)
    rw [Nat.cast_succ,show (n:ℝ) + 1 - R = r + 1 by unfold r; ring,
      split_at hq large r,inf_assoc,inf_eq_right.mpr lt,clip_last rep hw n]
    simp only [shift_at_iff hq large]
    constructor
    · rintro ⟨c,d,hc,hd,cap⟩
      obtain ⟨f,bounds,low⟩ := ih.mp hc
      refine ⟨Function.update f n d,?_,?_⟩
      · intro i hi
        by_cases e : i = n
        · subst i
          simpa using hd
        rw [Function.update_of_ne e]
        exact bounds i (mem_range.mpr (lt_of_le_of_ne (mem_range_succ_iff.mp hi) e))
      rw [sum_range_succ,Function.update_self]
      have same : ∑ i ∈ range n, Function.update f n d i = ∑ i ∈ range n, f i :=
        sum_congr rfl fun i hi => Function.update_of_ne (ne_of_lt (mem_range.mp hi)) _ _
      rw [same]
      exact (add_le_add low (le_refl d)).trans cap
    rintro ⟨f,hf,cap⟩
    rw [sum_range_succ] at cap
    refine ⟨_,_,ih.mpr ⟨f,fun i hi => hf i (mem_range_succ_iff.mpr (mem_range.mp hi).le),le_rfl⟩,
      hf n (by simp),cap⟩

theorem layer_height (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)
    (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R) :
    At q x a ↔ ∃ b : ℕ → ℝ, (∀ i ∈ range (2*R), At q level(w,R,i) (b i)) ∧
      (∑ i ∈ range (2*R), b i) ≤ a := by
  have hi : x ≤ C(((2*R : ℕ):ℝ) - R) := by
    rw [show ((2*R : ℕ):ℝ) - R = R by push_cast; ring]
    exact rep.le (.const _) fun k => (hw k).isBounded.2
  simpa only [inf_eq_left.mpr hi] using layer_prefix (a := a) hq large rep hw (2*R)

end HeightGeometry.Rate
