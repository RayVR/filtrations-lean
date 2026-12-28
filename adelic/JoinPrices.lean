import JoinComparison
import PriceSupport
import PriceMeasure

/-!
# One positive price for all segments and a prescribed join

The comparison theorem excludes a negative cost at zero.
A sum of segments that bounds the constant one suffices
to bound every continuous function on the test space.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}

variable {T : Type} [TopologicalSpace T] {q : E →ₗ[ℝ] C(T,ℝ)}
open Prices


/-- Charge the test function by the difference of two increments
and a signed multiple of the prescribed support. -/
def requests (q : E →ₗ[ℝ] C(T,ℝ)) (u : E → L) (A : I → E) :
    AddSubmonoid (C(T,ℝ) × ℝ) where
  carrier := ofPred fun z => ∃ (a : ℝ) (f g : C(T,ℝ)) (c d : ℝ),
    Increment q u f c ∧ Increment q u g d ∧ z.1+f ≤ a • roof q A+g ∧
      z.2+c = a*val (supAll (u ∘ A))+d
  zero_mem' := ⟨0,0,0,0,0,Increment.zero,Increment.zero,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,f,g,c,d,h,k,le,e⟩ ⟨b,f',g',c',d',h',k',le',e'⟩
    refine ⟨a+b,f+f',g+g',c+c',d+d',h.add h',k.add k',?_,?_⟩
    · rw [Prod.fst_add,add_add_add_comm,add_smul,add_add_add_comm (a • _)]
      exact add_le_add le le'
    rw [Prod.snd_add,add_add_add_comm,add_mul,add_add_add_comm (a*_)]
    exact congrArg₂ (·+·) e e'

variable (h : ConvexJoins u p) (det : Detects q u) (A : I → E)

include h det in
theorem safe : Consistent (requests q u A) := by
  rintro x ⟨a,f,g,c,d,hf,hg,le,e⟩
  change (0 : C(T,ℝ))+f ≤ _ at le
  rw [zero_add] at le
  change x+c = _ at e
  linarith only [e,Increment.compare_signed h det A hf hg a le]

variable {w : C(T,ℝ)} {b : ℝ} (hw : Increment q u w b) (cover : 1 ≤ w)
include hw cover in
theorem bounded [CompactSpace T] : Total (requests q u A) := by
  intro f
  refine ⟨‖f‖*b,0,0,‖f‖ • w,0,‖f‖*b,Increment.zero,hw.scale (norm_nonneg _),?_,by simp⟩
  simp only [add_zero,zero_smul,zero_add]
  refine le_trans ?_ (smul_le_smul_of_nonneg_left cover (norm_nonneg f))
  intro z
  change f z ≤ ‖f‖*(1:ℝ)
  rw [mul_one]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm z))

variable {φ : C(T,ℝ) →+ ℝ} (ok : Supports (requests q u A) φ)
include ok

theorem ordered : Monotone φ := by
  intro f g le
  have s := ok (f-g) 0 ⟨0,0,0,0,0,Increment.zero,Increment.zero,
    by simpa using (sub_nonpos.mpr le),by simp⟩
  rwa [map_sub,sub_nonpos] at s

theorem roof_cost : φ (roof q A) = val (supAll (u ∘ A)) := by
  apply le_antisymm
  · exact ok _ _ ⟨1,0,0,0,0,Increment.zero,Increment.zero,by simp,by simp⟩
  have e := ok (-roof q A) (-val (supAll (u ∘ A)))
    ⟨-1,0,0,0,0,Increment.zero,Increment.zero,by simp,by simp⟩
  rwa [map_neg,neg_le_neg_iff] at e

theorem increment_cost {x : C(T,ℝ)} {d : ℝ} (hx : Increment q u x d) : φ x = d := by
  apply le_antisymm
  · exact ok _ _ ⟨0,0,x,0,d,Increment.zero,hx,by simp,by simp⟩
  have e := ok (-x) (-d) ⟨0,x,0,d,0,hx,Increment.zero,by simp,by simp⟩
  rwa [map_neg,neg_le_neg_iff] at e

omit ok
open MeasureTheory

include h det hw cover in
theorem represents [CompactSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T] :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧
      (∫ z, roof q A z ∂μ) = val (supAll (u ∘ A)) ∧
      ∀ x, (∫ z, hinge q x z ∂μ) = val (u 0 ⊔ u x) := by
  obtain ⟨φ,hφ⟩ := (supports_iff (bounded A hw cover)).mpr (safe h det A)
  obtain ⟨μ,fin,rep⟩ := measure_price (ordered A hφ)
  exact ⟨μ,fin,(rep _).trans (roof_cost A hφ),
    fun x => (rep _).trans (increment_cost A hφ (Increment.segment h x))⟩

end HeightGeometry.Joins
