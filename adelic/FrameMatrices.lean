import RaiseAll
import ColumnExtensions

/-!
# From the row law to the full matrix law over a field

The rank axioms give all finite joins in one frame.
From this point on the probability law need not be
Gaussian. One common translation makes the required
minima representable. It adds exactly the same amount
to the matrix value and to the best basis weight.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set MeasureTheory
open Gaussian Discrete Discrete.PartitionProfile

namespace HeightGeometry.Columns
open Joins Bases

variable {K I R : Type} [Field K] [Fintype I] [Fintype R]
variable (W : ConvexLogVolume K) (g : LocalPerm) {A : Matrix R I K}
  (onto : Function.Surjective A.mulVec)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "U" => (W.lattice ∘ frame g)

variable {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : Measure Ω}
  {r : Ω → ((Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P) (values : Values (W.lattice ∘ frame g) r P)

include onto ir values

theorem matrix_of_joins (X : I → V) :
    Integrable (fun a => best K (col A) (fun i => r a (X i))) P ∧
    W.vol A (frame g ∘ X) = ∫ a, best K (col A) (fun i => r a (X i)) ∂P := by
  let Y : Option I → V := fun i => i.elim 0 X
  let D (q : Option I × Option I) := Y q.1 - Y q.2
  let h := compensation r Y
  let F (i : Option I) (a : Ω) := h a + r a (Y i)
  let low (a : Ω) := Finset.univ.inf' Finset.univ_nonempty (fun i => F i a)
  have inc (i : I) (a : Ω) : low a ≤ F (some i) a :=
    Finset.inf'_le _ (Finset.mem_univ (some i))
  have closed (f : Ω → ℝ) (s : Selection F f) : Polyhedral r f := selected (Y := Y) s
  have ss (i : Option I) : Selection F (F i) := Selection.single _
  have sl : Selection F low := Selection.inf (F := F) Finset.univ_nonempty (fun i _ => ss i)
  obtain ⟨Q,hq⟩ := (closed _ sl).exists_rep (U)
  have ext : ExtendsBy W g r P R h := all_extra W g ir values Finset.univ D
  obtain ⟨T,B,gen,rep,eq⟩ := ext _ _ onto X
  have span := col_span onto
  obtain ⟨int,vol⟩ := raise_all ir values closed span inc hq sl (power_value W g R Q)
    (fun i => ss (some i)) rep gen
  let f (a : Ω) := best K (col A) (fun i => r a (X i))
  let c (a : Ω) := (Fintype.card R:ℝ) * h a
  have law : optimum K (col A) (fun j => F (some j)) = fun a => c a + f a :=
    funext fun a => translate span (h a) (fun i => r a (X i))
  have hi : Integrable h P := (extra_poly (r := r) Finset.univ D).integrable ir
  have ci : Integrable c P := hi.const_mul _
  rw [law] at int vol
  have fi : Integrable f P := by
    have diff := int.sub ci
    simpa only [Pi.sub_def,add_sub_cancel_left] using diff
  refine ⟨fi,?_⟩
  rw [eq,integral_add ci fi] at vol
  unfold c at vol
  rw [integral_const_mul] at vol
  change _ = ∫ a, f a ∂P
  linarith only [vol]

end HeightGeometry.Columns
