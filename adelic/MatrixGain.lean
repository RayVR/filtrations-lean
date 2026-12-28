import ColumnPreimage
import ColumnRaise

/-!
# The volume gain equals the expected basis gain

The preimage in the raised direction accounts for
the part of the new weight already present. Its value
is the expected minimum with the old price.
-/

noncomputable section
open Set Matrix ValuedModule MetricLattice ValuedLattice
namespace HeightGeometry.Columns
variable {K R I : Type} [Field K] [Fintype R] {M : ValuedModule K}
  {v : I → Matrix R Unit K} {U : I → M.Sub Unit} {B : M.Sub R}
  {A C : M.Sub Unit} {i : I}
open MeasureTheory HeightGeometry.Joins HeightGeometry.Bases
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {Ω J : Type} [Nonempty Ω] [MeasurableSpace Ω] {r : Ω → E →ₗ[ℝ] ℝ}
  {P : Measure Ω} {u : E → M.Sub Unit} {X : J → Ω → ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P)
  (values : Values u r P) (closed : ∀ f, Selection X f → Polyhedral r f)
variable [Fintype I] {F : I → Ω → ℝ} {g : Ω → ℝ}
variable {V : I → M.Sub Unit} {G : I → Ω → ℝ}

def optimum (K : Type) [Field K] {R I Ω : Type} [Fintype I]
    (v : I → Matrix R Unit K) (F : I → Ω → ℝ) (a : Ω) :=
  best K v (fun j => F j a)

include ir values closed

theorem matrix_gain (gen : Generates v U B)
    (sel : ∀ j, Selection X (F j)) (rep : ∀ j, Represents u r (F j) (U j))
    (sg : Selection X (G i)) (hg : Represents u r (G i) (V i))
    (off : ∀ j, j ≠ i → G j = F j) (inc : ∀ ω, F i ω ≤ G i ω)
    (int : Integrable (optimum K v F) P)
    (eq : val B = ∫ a, optimum K v F a ∂P) :
    Integrable (optimum K v G) P ∧
    val ((V i).mapSup (v i) B) = ∫ a, optimum K v G a ∂P := by
  have fixed (a : Ω) (j : I) (ne : j ≠ i) : G j a = F j a := congrFun (off j ne) a
  by_cases zero : v i = 0
  · have same : optimum K v G = optimum K v F := funext fun a => ignored (fixed a) zero
    rw [same,zero_image zero]
    exact ⟨int,eq⟩
  let p (a : Ω) := price K v i (fun j => F j a)
  have priceRep := price_preimage ir values closed gen zero sel rep sg hg
  let w (a : Ω) := min (p a) (G i a)
  have law : optimum K v G = optimum K v F + (G i - w) := by
    funext a
    change best K v _ = best K v _ + (G i a - min (p a) (G i a))
    rw [gain (fixed a) zero (inc a)]
    change optimum K v F a + max 0 (G i a - p a) = _
    rcases le_total (p a) (G i a) with le|le
    · rw [min_eq_left le,max_eq_right (sub_nonneg.mpr le)]
      rfl
    rw [min_eq_right le,max_eq_left (sub_nonpos.mpr le),sub_self]
    rfl
  have gi : Integrable (G i) P := hg.polyhedral.integrable ir
  have wi : Integrable w P := priceRep.polyhedral.integrable ir
  rw [law,increase,eq,hg.value values,priceRep.value values]
  refine ⟨int.add (gi.sub wi),?_⟩
  simp only [Pi.add_apply]
  rw [integral_add int (gi.sub wi)]
  simp only [Pi.sub_apply]
  rw [integral_sub gi wi]

end HeightGeometry.Columns
