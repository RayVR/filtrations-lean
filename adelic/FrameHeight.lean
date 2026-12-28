import ProbeDepth
import ProjectiveScale

/-!
# The height from finite diagrams

At level m^m the two distances use the coordinate ideal
and the principal ideal of one power sum. The frame
and the coordinate graphs determine these two subgroups.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {U V : Type*} [Dist U] [Dist V]
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι]
open Powers

def test (C : Sub R → U) (x : ι → R) (m : ℕ) : ℝ :=
  3 * Marks.reading (C ⊤) (C (values (Ideal.span {probe x m}))) / m -
  3 * Marks.reading (C ⊤) (C (values (Ideal.span (range x))))

def sequence (C : ∀ n, Level L n → U) (x : ι → 𝓞 L) (m : ℕ) : ℝ :=
  test (C (m^m)) (reduce L (m^m) ∘ x) m

theorem Measures.height {C : ∀ n, Level L n → U} (h : Measures C)
    {x : ι → 𝓞 L} (hx : x ≠ 0) :
    Tendsto (sequence C x) atTop (𝓝 (absLogHeight (liftTuple x))) := by
  have good : Ideal.span (Set.range x) ≠ ⊥ := fun eq =>
    (index_pos x hx).ne' (Ideal.absNorm_eq_zero_iff.mpr eq)
  refine (height_rate x hx).congr' ?_
  filter_upwards [h.powers hx,depth_large.eventually (h.stable good)] with m a b
  simp only [Ideal.map_span,← Set.range_comp] at b
  unfold sequence test
  rw [a,b]
  ring

theorem Measures.projective {C : ∀ n, Level L n → U} (h : Measures C)
    {x : ι → 𝓞 L} {y : ι → L} (hy : y ≠ 0)
    {c : L} (hc : c ≠ 0) (e : liftTuple x = c • y) :
    Tendsto (sequence C x) atTop (𝓝 (absLogHeight y)) := by
  rw [← Marks.change_scale hc e]
  apply h.height
  intro z
  have f : liftTuple x = 0 := by ext; simp [liftTuple,z]
  exact smul_ne_zero hc hy (e.symm.trans f)

end HeightGeometry.Coordinates
