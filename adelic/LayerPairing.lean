import GridRecovery

/-!
# Local terms and inner products on a finite grid

The same formula works for the two lattices of the construction.
One can use subspaces or subbundles. The mark on the right of
the pairing is arbitrary.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit
  Filter Topology Finset RealFiltration MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Layers

variable {L : Type*} [CompleteMetricLattice L]
  {q : ℕ → ℝ≥0} {x y : Ultrapower (RealFiltration L)}
  {w v : ℕ → RealFiltration L} {R : ℕ}

local notation "U" => (hyperfilter ℕ)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : Ultrapower (RealFiltration L))
local notation "allL" => (ofConst U (indicator (⊤ : L)))
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) :
    Ultrapower (RealFiltration L))

theorem rep_indicator (S : ℕ → L) :
    Represents (fun k => indicator (S k)) pt(S) := by
  refine ⟨isBoundedUnder_of_eventually_le (a := Real.sqrt (val (⊤ : L)))
    (.of_forall fun k => ?_),rfl⟩
  rw [← Real.sqrt_sq (CatZeroCone.norm_nonneg (indicator (S k))),
    ← CatZeroCone.inner_self,inner_indicator_indicator,inf_idem]
  exact Real.sqrt_le_sqrt (val_mono le_top)

theorem lovasz_forward {f : RealFiltration L} (hf : f.HasIntegerJumps R) {χ : L → ℝ}
    (zero : χ ⊥ = 0) :
    f.lovasz χ + R * χ ⊤ =
      ∑ j ∈ range (2*R), χ (f.step ((j:ℝ)+1-R)) := by
  rw [hf.lovasz_eq_sum zero,sub_add_cancel,← Finset.sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ 2*R-1),Nat.cast_sub (by omega : 1 ≤ 2*R)]
  push_cast
  ring_nf

theorem inner_layers (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R)
    (y : Ultrapower (RealFiltration L)) :
    ⟪x,y⟫ + R * ⟪allL,y⟫ = ∑ i ∈ range (2*R), ⟪level(w,R,i),y⟫ := by
  have main := (rep.tendsto_inner y.represents_out).add
    (((Represents.const (indicator (⊤ : L))).tendsto_inner y.represents_out).const_mul (R:ℝ))
  have sum := tendsto_finsetSum (range (2*R)) fun i _ =>
    (rep_indicator (fun k => (w k).step ((i:ℝ)+1-R))).tendsto_inner y.represents_out
  refine tendsto_nhds_unique (main.congr' (.of_forall fun k => ?_)) sum
  rw [RealFiltration.inner_eq_lovasz (w k)]
  exact lovasz_forward (hw k) (inner_indicator_bot _)

theorem local_layers {ν : ℝ} (P : FiltrationPairing L ν) (hq : ∀ k, 0 < q k)
    (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R)
    (y : Ultrapower (RealFiltration L)) :
    (P.atScales hq).pair x y + R * (P.atScales hq).pair allL y =
      ∑ i ∈ range (2*R), (P.atScales hq).pair level(w,R,i) y := by
  have main := (P.tendsto_atScales hq rep y.represents_out).add
    ((P.tendsto_atScales hq (Represents.const (indicator (⊤ : L))) y.represents_out).const_mul (R:ℝ))
  have sum := tendsto_finsetSum (range (2*R)) fun i _ =>
    P.tendsto_atScales hq (rep_indicator (fun k => (w k).step ((i:ℝ)+1-R))) y.represents_out
  refine tendsto_nhds_unique (main.congr' (.of_forall fun k => ?_)) sum
  rw [P.eq_lovasz (hw k).isFinite,← mul_div_assoc,← add_div,← sum_div]
  exact congrArg (· / (q k:ℝ)) (lovasz_forward (hw k) (P.pair_indicator_bot _))

end HeightGeometry.Layers
