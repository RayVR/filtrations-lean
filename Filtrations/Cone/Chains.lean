import Filtrations.Cone.Complements

/-!
# Weighted chains with reverse complements

Store the finest level first. Each entry describes one interval of
positive width. Its point and its complement sum to a common total z.
-/

noncomputable section
namespace Filtrations.Cone

variable {P : Type*} [MetricSpace P] (c : Cone P)
local notation "J" => polar c.apex
local infixl:65 " ⊞ " => c.add
local infixr:73 " •₊ " => c.scale

/-- One positive interval in a pair of opposite chains. -/
structure Layer (P : Type*) where
  width : ℝ
  positive : 0 < width
  point : P
  rest : P

/-- A finer point carries at least the full mass of a coarser one.
The complementary points occur in reverse order. -/
def Finer (z : P) (fine coarse : Layer P) : Prop :=
  J coarse.point z ≤ J coarse.point fine.point ∧
  J fine.rest z ≤ J coarse.rest fine.rest ∧ 0 ≤ J coarse.point fine.rest

/-- Each pair sums to z and the levels satisfy the triangular comparisons. -/
def Paired (z : P) (l : List (Layer P)) : Prop :=
  (∀ i ∈ l, i.point ⊞ i.rest = z) ∧ l.Pairwise (c.Finer z)

/-- Use the indicated order of addition, without any associativity assumption. -/
def combine (f : Layer P → P) : List (Layer P) → P
  | [] => c.apex
  | i :: l => (i.width •₊ f i) ⊞ combine f l

def width (l : List (Layer P)) : ℝ := (l.map Layer.width).sum

omit [MetricSpace P] in
theorem width_mul (l : List (Layer P)) (r : ℝ) :
    width l * r = (l.map fun i => i.width * r).sum :=
  (List.sum_map_hom l Layer.width (AddMonoidHom.mulRight r)).symm

omit [MetricSpace P] in
theorem width_pos {l : List (Layer P)} (hl : l ≠ []) : 0 < width l := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons i l ih =>
    rw [width, List.map_cons, List.sum_cons]
    rcases eq_or_ne l [] with rfl | hn
    · simpa using i.positive
    · exact add_pos i.positive (ih hn)

theorem linear_lower (f : Layer P → P) (l : List (Layer P)) (t : P) :
    (l.map fun i => i.width * J (f i) t).sum ≤ J (c.combine f l) t := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, combine, c.symm c.apex t, c.at_apex, le_rfl]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, combine]
    refine le_trans ?_ (c.superadditive _ _ _)
    rw [c.homogeneous _ i.positive.le]
    exact add_le_add le_rfl ih

private theorem layer_mass {z : P} {i : Layer P} (he : i.point ⊞ i.rest = z) :
    J i.point z + J i.rest z = J z z := by
  exact (c.on_ray (z := z) zero_lt_one (he.trans (c.one_scale z).symm)).trans (one_mul _)

private theorem sums_mass {z : P} {l : List (Layer P)} (hc : c.Paired z l) :
    (l.map fun i => i.width * J i.point z).sum +
      (l.map fun i => i.width * J i.rest z).sum = width l * J z z := by
  induction l with
  | nil => simp [width]
  | cons i l ih =>
    have ht : c.Paired z l :=
      ⟨fun j hj => hc.1 j (List.mem_cons_of_mem _ hj), (List.pairwise_cons.mp hc.2).2⟩
    have hi := c.layer_mass (i := i) (hc.1 i (by simp))
    specialize ih ht
    unfold width at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    linarith [congrArg (fun v => i.width*v) hi]

private theorem exact_mass_of_sum {z : P} {l : List (Layer P)}
    (hc : c.Paired z l) (hn : l ≠ [])
    (he : c.combine Layer.point l ⊞ c.combine Layer.rest l = width l •₊ z) :
    J (c.combine Layer.point l) z = (l.map fun i => i.width * J i.point z).sum := by
  have h1 := c.on_ray (width_pos hn) he
  have h2 := c.sums_mass hc
  have h3 := c.linear_lower Layer.point l z
  have h4 := c.linear_lower Layer.rest l z
  exact le_antisymm (by linarith) h3

private theorem mixed_tests {a r b u z : P} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a ⊞ r = s •₊ z) (hb : b ⊞ u = t •₊ z)
    (hab : t * J a z ≤ J a b) (hru : s * J u z ≤ J r u) (hau : 0 ≤ J a u) :
    c.Splits b u a ∧ c.Splits a r u := by
  constructor
  · apply le_antisymm _ (c.superadditive _ _ _)
    rw [hb, c.homogeneous _ ht, c.symm z a, c.symm b a, c.symm u a]
    exact le_add_of_le_of_nonneg hab hau
  · apply le_antisymm _ (c.superadditive _ _ _)
    rw [ha, c.homogeneous _ hs, c.symm z u]
    exact le_add_of_nonneg_of_le hau hru

/-- A whole chain and its reverse complement sum to the scaled total. -/
theorem combine_paired {z : P} {l : List (Layer P)} (hc : c.Paired z l) :
    c.combine Layer.point l ⊞ c.combine Layer.rest l = width l •₊ z := by
  induction l with
  | nil =>
    simp only [combine, width, List.map_nil, List.sum_nil, c.add_apex]
    symm
    apply c.eq_of_ge
    rw [c.scale_self le_rfl, c.at_apex, c.at_apex]
    simp
  | cons i l ih =>
    have hi := hc.1 i (by simp)
    have ht : c.Paired z l :=
      ⟨fun j hj => hc.1 j (List.mem_cons_of_mem _ hj), (List.pairwise_cons.mp hc.2).2⟩
    have ho := (List.pairwise_cons.mp hc.2).1
    have hb : (i.width •₊ i.point) ⊞ (i.width •₊ i.rest) = i.width •₊ z := by
      rw [← c.scale_add i.positive.le, hi]
    rw [combine, combine, show width (i :: l) = i.width + width l by simp [width]]
    rcases eq_or_ne l [] with rfl | hn
    · simpa only [combine, c.add_apex, width, List.map_nil, List.sum_nil, add_zero] using hb
    have hs := width_pos hn
    have ha := ih ht
    let a := c.combine Layer.point l
    let r := c.combine Layer.rest l
    have hab : J a z ≤ J a i.point := by
      rw [show J a z = _ from c.exact_mass_of_sum ht hn ha]
      refine le_trans ?_ (c.linear_lower Layer.point l i.point)
      apply List.sum_le_sum
      exact fun j hj => mul_le_mul_of_nonneg_left (ho j hj).1 j.positive.le
    have hru : width l * J i.rest z ≤ J r i.rest := by
      refine le_trans ?_ (c.linear_lower Layer.rest l i.rest)
      rw [width_mul]
      apply List.sum_le_sum
      exact fun j hj => mul_le_mul_of_nonneg_left (ho j hj).2.1 j.positive.le
    have hau : 0 ≤ J a i.rest := by
      refine le_trans ?_ (c.linear_lower Layer.point l i.rest)
      apply List.sum_nonneg
      intro w hw
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact mul_nonneg j.positive.le (ho j hj).2.2
    have hx : i.width * J a z ≤ J a (i.width •₊ i.point) := by
      rw [c.scale_right i.positive.le]
      exact mul_le_mul_of_nonneg_left hab i.positive.le
    have hy : width l * J (i.width •₊ i.rest) z ≤ J r (i.width •₊ i.rest) := by
      rw [c.scale_right i.positive.le, c.homogeneous _ i.positive.le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hru i.positive.le
    have hz : 0 ≤ J a (i.width •₊ i.rest) := by
      rw [c.scale_right i.positive.le]; exact mul_nonneg i.positive.le hau
    have hm := c.mixed_tests hs.le i.positive.le ha hb hx hy hz
    rw [c.comm (i.width •₊ i.point) a, c.comm (i.width •₊ i.rest) r, add_comm i.width]
    exact c.add_complements hs i.positive ha hb hm.1 hm.2

theorem combine_mass {z : P} {l : List (Layer P)} (hc : c.Paired z l) :
    J (c.combine Layer.point l) z = (l.map fun i => i.width * J i.point z).sum := by
  rcases eq_or_ne l [] with rfl | hn
  · simp only [combine, List.map_nil, List.sum_nil, c.symm c.apex z, c.at_apex]
  exact c.exact_mass_of_sum hc hn (c.combine_paired hc)

end Filtrations.Cone
