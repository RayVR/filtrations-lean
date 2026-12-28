import Filtrations.Geometry.Interpolation
import Filtrations.Lattice.Diagonal

/-!
# A finite independence test for interpolation

A pair of levels and a subset of the lattice index each possible
obstruction. Only strict comparisons of affine functions of the fraction
remain. Ties between thresholds require no perturbation.
-/

noncomputable section
open Set

namespace Filtrations
variable {L : Type*} [Lattice L] [BoundedOrder L]

namespace Rank

variable (h : Rank L)

/-- The fraction is the coefficient of the first flag. -/
def Admits (A B : Flag L) (u : ℝ) : Prop := ∃ C, h.Between A B C u (1-u)

variable [Fintype L]

theorem splits_diagonal {A B C : Flag L} (hc : h.Splits A B C) :
    C = A.diagonal B := by
  apply Flag.eq_of_pos
  intro s hs
  apply le_antisymm
  · exact (A.le_diagonal_iff B s _).mpr fun _ _ ha hb he => hc.upper ha hb he
  exact hc.greatest hs ((A.le_diagonal_iff B s _).mp le_rfl)

theorem exists_splits_iff (A B : Flag L) :
    (∃ C, h.Splits A B C) ↔
    ∀ a b : ℝ, 0 < a → 0 < b → h.conditional (A a) (B b) (A.diagonal B (a+b)) = 0 := by
  constructor
  · rintro ⟨C,hc⟩
    rw [← h.splits_diagonal hc]
    exact fun a b ha hb => (hc a b ha hb).1
  · intro hi
    refine ⟨A.diagonal B, fun a b ha hb => ⟨hi a b ha hb,
      (A.le_diagonal_iff B _ _).mp le_rfl a b ha hb rfl, ?_, ?_⟩⟩
    · apply (A.le_diagonal_iff B b _).mpr
      intro r s _ hs he
      exact (A.anti (show r ≤ a+b by linarith)).trans le_sup_left
    · apply (A.le_diagonal_iff B a _).mpr
      intro r s hr _ he
      exact (B.anti (show s ≤ a+b by linarith)).trans le_sup_right

end Rank

namespace Flag

/-- An actual nonzero level. -/
def Active (A : Flag L) (x : L) : Prop := x ≠ ⊥ ∧ A.entry x < A.weight x

theorem active_of_level (A : Flag L) {a : ℝ} (ha : 0 < a) (hx : A a ≠ ⊥) :
    A.Active (A a) := by
  have he := (A.level_iff hx a).mp ⟨ha,rfl⟩
  exact ⟨hx,he.1.trans_le he.2⟩

theorem active_dilate (A : Flag L) {u : ℝ} (hu : 0 < u) (x : L) :
    (A.dilate u hu).Active x ↔ A.Active x := by
  unfold Active
  refine and_congr_right fun hx => ?_
  rw [entry_dilate, weight_dilate _ _ hx, mul_lt_mul_iff_of_pos_left hu]

private theorem add_intervals {l r p q s : ℝ} (hl : l < r) (hp : p < q)
    (hd : l+p < s) (hu : s ≤ r+q) :
    ∃ a b, (l < a ∧ a ≤ r) ∧ (p < b ∧ b ≤ q) ∧ a+b=s := by
  rcases le_or_gt s (l+q) with hs | hs
  · obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hl (show l < s-p by linarith))
    exact ⟨a,s-a,⟨ha,((lt_min_iff.mp ha').1).le⟩,
      ⟨by linarith [(lt_min_iff.mp ha').2],by linarith⟩,by ring⟩
  exact ⟨s-q,q,⟨by linarith,by linarith⟩,⟨hp,le_rfl⟩,by ring⟩

theorem joint_levels_iff {A B : Flag L} {x y : L}
    (hx : A.Active x) (hy : B.Active y) (s : ℝ) :
    (∃ a b : ℝ, (0 < a ∧ A a = x) ∧ (0 < b ∧ B b = y) ∧ a+b=s) ↔
      A.entry x + B.entry y < s ∧ s ≤ A.weight x + B.weight y := by
  simp only [level_iff A hx.1, level_iff B hy.1]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨add_lt_add ha.1 hb.1,add_le_add ha.2 hb.2⟩
  exact fun hs => add_intervals hx.2 hy.2 hs.1 hs.2

end Flag

/-- A choice of nonzero levels and the upper set on one diagonal. -/
structure Cell (L : Type*) where
  x : L
  y : L
  upper : Finset L

namespace Cell

def lower (t : Cell L) (A B : Flag L) : Option (↥t.upper) → ℝ × ℝ
  | none => (A.entry t.x, B.entry t.y)
  | some z => (A.entry z.val, B.entry z.val)

def higher (t : Cell L) (A B : Flag L) : Option {z // z ∉ t.upper} → ℝ × ℝ
  | none => (A.weight t.x, B.weight t.y)
  | some z => (A.entry z.val, B.entry z.val)

def value (u : ℝ) (p : ℝ × ℝ) : ℝ := u*p.1 + (1-u)*p.2

/-- All lower cutoffs are strictly below all upper cutoffs. -/
def Occurs (t : Cell L) (A B : Flag L) (u : ℝ) : Prop :=
  ∀ i j, value u (t.lower A B i) < value u (t.higher A B j)

def Bad (t : Cell L) (h : Rank L) (A B : Flag L) : Prop :=
  A.Active t.x ∧ B.Active t.y ∧ h.conditional t.x t.y (t.upper.inf id) ≠ 0

variable [Fintype L]

theorem occurs_iff (t : Cell L) (A B : Flag L) {u : ℝ} (hu : 0 < u) (hv : 0 < 1-u)
    (hx : t.x ≠ ⊥) (hy : t.y ≠ ⊥) :
    t.Occurs A B u ↔ ∃ s : ℝ,
      ((A.dilate u hu).entry t.x + (B.dilate (1-u) hv).entry t.y < s ∧
       s ≤ (A.dilate u hu).weight t.x + (B.dilate (1-u) hv).weight t.y) ∧
      (A.dilate u hu).upperSet (B.dilate (1-u) hv) s = t.upper := by
  classical
  simp only [Flag.entry_dilate, Flag.weight_dilate _ _ hx, Flag.weight_dilate _ _ hy]
  constructor
  · intro ho
    obtain ⟨j,hj⟩ := Finite.exists_min fun j => value u (t.higher A B j)
    refine ⟨_,⟨ho none j,hj none⟩,?_⟩
    ext z
    rw [Flag.mem_upperSet, Flag.entry_dilate, Flag.entry_dilate]
    constructor
    · intro hz
      by_contra hn
      exact not_lt_of_ge (hj (some ⟨z,hn⟩)) hz
    exact fun hz => ho (some ⟨z,hz⟩) j
  · rintro ⟨s,⟨hlo,hhi⟩,he⟩ i j
    apply lt_of_lt_of_le (b := s)
    · cases i with
      | none => exact hlo
      | some z =>
        obtain ⟨z,hz⟩ := z
        rw [← he, Flag.mem_upperSet, Flag.entry_dilate, Flag.entry_dilate] at hz
        exact hz
    cases j with
    | none => exact hhi
    | some z =>
      obtain ⟨z,hz⟩ := z
      rw [← he, Flag.mem_upperSet, Flag.entry_dilate, Flag.entry_dilate] at hz
      exact not_lt.mp hz

end Cell

namespace Rank

variable (h : Rank L) [Fintype L]

/-- A finite certificate of failure, including the strict comparisons at ties. -/
theorem forbidden_iff (A B : Flag L) {u : ℝ} (hu : 0 < u) (hv : 0 < 1-u) :
    ¬ h.Admits A B u ↔ ∃ t : Cell L, t.Bad h A B ∧ t.Occurs A B u := by
  let U := A.dilate u hu
  let V := B.dilate (1-u) hv
  have he : h.Admits A B u ↔ ∃ C, h.Splits U V C :=
    exists_congr fun C => h.between_iff A B C hu hv (by ring)
  rw [he, h.exists_splits_iff]
  constructor
  · intro hn
    push_neg at hn
    obtain ⟨a,b,ha,hb,hn⟩ := hn
    have hx : U a ≠ ⊥ := by
      intro hz
      apply hn
      simp only [conditional, hz, bot_sup_eq]
      ring
    have hy : V b ≠ ⊥ := by
      intro hz
      apply hn
      simp only [conditional, hz, bot_sup_eq, sup_bot_eq]
      ring
    have hu' := U.active_of_level ha hx
    have hv' := V.active_of_level hb hy
    let t : Cell L := ⟨U a,V b,U.upperSet V (a+b)⟩
    refine ⟨t,⟨(A.active_dilate hu _).mp hu', (B.active_dilate hv _).mp hv', hn⟩,?_⟩
    exact (t.occurs_iff A B hu hv hx hy).mpr ⟨a+b,
      (Flag.joint_levels_iff hu' hv' _).mp ⟨a,b,⟨ha,rfl⟩,⟨hb,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨t,⟨hx,hy,hn⟩,ho⟩ hall
    obtain ⟨s,hxy,hs⟩ := (t.occurs_iff A B hu hv hx.1 hy.1).mp ho
    obtain ⟨a,b,⟨ha,ha'⟩,⟨hb,hb'⟩,hab⟩ := (Flag.joint_levels_iff
      ((A.active_dilate hu _).mpr hx) ((B.active_dilate hv _).mpr hy) s).mpr hxy
    specialize hall a b ha hb
    change U a = t.x at ha'
    change V b = t.y at hb'
    change U.upperSet V s = t.upper at hs
    rw [ha',hb',hab, Flag.diagonal_apply, hs] at hall
    exact hn hall

end Rank
end Filtrations
