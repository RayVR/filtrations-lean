import Filtrations.Cone.Chains

/-!
# The weighted comparison

The two sums follow the order of the input lists. The cross term has
an upper bound if each complementary point accounts for the missing mass.
-/

noncomputable section
namespace Filtrations.Cone

variable {P : Type*} [MetricSpace P] (c : Cone P)
local notation "J" => polar c.apex
local infixl:65 " ⊞ " => c.add
local infixr:73 " •₊ " => c.scale

/-- The integral of a constant on each rectangle of the two chains. -/
def table (l m : List (Layer P)) (k : Layer P → Layer P → ℝ) : ℝ :=
  (m.map fun j => j.width * (l.map fun i => i.width * k i j).sum).sum

/-- The table of pointwise pairings. -/
def energy (l m : List (Layer P)) : ℝ := table l m fun i j => J i.point j.point

omit [MetricSpace P] in
theorem width_nonneg (l : List (Layer P)) : 0 ≤ width l := by
  rcases eq_or_ne l [] with rfl | hn
  · simp [width]
  exact (width_pos hn).le

theorem combine_lower (l m : List (Layer P)) :
    c.energy l m ≤ J (c.combine Layer.point l) (c.combine Layer.point m) := by
  rw [c.symm]
  refine le_trans ?_ (c.linear_lower Layer.point m _)
  apply List.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ j.positive.le
  rw [c.symm]
  exact c.linear_lower Layer.point l _

/-- A bound on the cost of each missing part yields an upper bound on
the pairing of the entire chains. -/
theorem combine_upper {z : P} {l m : List (Layer P)} (hl : c.Paired z l)
    (hm : c.Paired z m) (k : Layer P → Layer P → ℝ)
    (hk : ∀ i ∈ l, ∀ j ∈ m, J i.point z ≤ k i j + J i.point j.rest) :
    J (c.combine Layer.point l) (c.combine Layer.point m) ≤ table l m k := by
  let p := c.combine Layer.point l
  have h := c.super_right (c.combine Layer.point m) (c.combine Layer.rest m) p
  rw [c.combine_paired hm, c.scale_right (width_nonneg m)] at h
  suffices width m * J p z ≤ table l m k + J p (c.combine Layer.rest m) by
    change J p (c.combine Layer.point m) ≤ table l m k
    linarith
  rw [c.symm p (c.combine Layer.rest m)]
  refine le_trans ?_ (add_le_add le_rfl (c.linear_lower Layer.rest m p))
  rw [width_mul, table, ← List.sum_map_add]
  apply List.sum_le_sum
  intro j hj
  rw [← mul_add, c.symm j.rest p]
  apply mul_le_mul_of_nonneg_left _ j.positive.le
  refine le_trans ?_ (add_le_add le_rfl (c.linear_lower Layer.point l j.rest))
  rw [show J p z = _ from c.combine_mass hl, ← List.sum_map_add]
  apply List.sum_le_sum
  intro i hi
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hk i hi j hj) i.positive.le

private theorem exact_column {z : P} {i : Layer P} {l : List (Layer P)}
    (h : c.Paired z (i :: l)) :
    J (c.combine Layer.point l) i.point = (l.map fun j => j.width * J j.point i.point).sum := by
  have hl : c.Paired z l :=
    ⟨fun j hj => h.1 j (List.mem_cons_of_mem _ hj), (List.pairwise_cons.mp h.2).2⟩
  have ho := (List.pairwise_cons.mp h.2).1
  have ht := c.super_right i.point i.rest (c.combine Layer.point l)
  rw [h.1 i (by simp), c.combine_mass hl] at ht
  have hu : 0 ≤ J (c.combine Layer.point l) i.rest := by
    refine le_trans ?_ (c.linear_lower Layer.point l i.rest)
    apply List.sum_nonneg
    intro w hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    exact mul_nonneg j.positive.le (ho j hj).2.2
  refine le_antisymm (le_trans (le_trans (le_add_of_nonneg_right hu) ht) ?_)
    (c.linear_lower Layer.point l i.point)
  apply List.sum_le_sum
  exact fun j hj => mul_le_mul_of_nonneg_left (ho j hj).1 j.positive.le

private theorem energy_cons (i : Layer P) (l : List (Layer P)) :
    c.energy (i :: l) (i :: l) = i.width^2 * J i.point i.point +
      c.energy l l + 2*i.width * (l.map fun j => j.width * J j.point i.point).sum := by
  unfold energy table
  simp only [List.map_cons, List.sum_cons, mul_add]
  rw [List.sum_map_add]
  have ht : (l.map fun j => j.width * (i.width * J i.point j.point)).sum =
      i.width * (l.map fun j => j.width * J j.point i.point).sum := by
    change _ = (AddMonoidHom.mulLeft i.width) _
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    change _ = i.width * (j.width * J j.point i.point)
    rw [c.symm i.point j.point, mul_left_comm]
  rw [ht]
  ring

/-- A chain has exactly its own table energy, even in a nonlinear cone. -/
theorem combine_self {z : P} {l : List (Layer P)} (h : c.Paired z l) :
    J (c.combine Layer.point l) (c.combine Layer.point l) = c.energy l l := by
  induction l with
  | nil => simp [combine, energy, table, c.at_apex]
  | cons i l ih =>
    have hl : c.Paired z l :=
      ⟨fun j hj => h.1 j (List.mem_cons_of_mem _ hj), (List.pairwise_cons.mp h.2).2⟩
    rw [combine, c.sum_self, c.scale_self i.positive.le, ih hl,
      c.homogeneous _ i.positive.le, c.symm i.point (c.combine Layer.point l),
      c.exact_column h, c.energy_cons]
    ring

/-- Squared distance dominates the deficit in the cross table. -/
theorem distance_lower {z : P} {l m : List (Layer P)} (hl : c.Paired z l)
    (hm : c.Paired z m) (k : Layer P → Layer P → ℝ)
    (hk : ∀ i ∈ l, ∀ j ∈ m, J i.point z ≤ k i j + J i.point j.rest) :
    c.energy l l + c.energy m m - 2 * table l m k ≤
      dist (c.combine Layer.point l) (c.combine Layer.point m) ^ 2 := by
  rw [c.distance_formula, c.combine_self hl, c.combine_self hm]
  linarith [c.combine_upper hl hm k hk]

end Filtrations.Cone
