import BoxDegreeGap
import Rate

/-!
# The ordinary height gap disappears at every divergent scale

On any finite definable flag the gap is c times the mean.
The means after division by the mesh denominator converge.
A further division by any divergent scale kills the gap.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}
open RealFiltration CatZeroCone CatZeroCone.Ultralimit FiltrationCone HeightGeometry
open scoped NNReal
variable (A : AdelicModel F) (c : ℝ≥0)
local notation "X₀" => FiltrationCone.mk (dimensionHeight A c)
local notation "Y₀" => FiltrationCone.mk (projectionHeight A c)

theorem height_gap (w : A.M.Filtration) (fin : w.IsFinite)
    (hw : w.StepsIn {U | IsDefinableFrom A.steps U}) :
    (dimensionHeight A c).height w = (projectionHeight A c).height w + c * w.mean := by
  let d : A.M.Sub Unit → ℝ := (dimensionHeight A c).boxDeg 0
  let p : A.M.Sub Unit → ℝ := (projectionHeight A c).boxDeg 0
  let m : A.M.Sub Unit → ℝ := fun U => (c:ℝ) * MetricLattice.val U
  have eq (U : A.M.Sub Unit) (hu : IsDefinableFrom A.steps U) : (d+m) U = p U := by
    change (dimensionHeight A c).boxDeg 0 U + c * dim U = (projectionHeight A c).boxDeg 0 U
    rw [dimension_box_degree _ _ hu,projection_box_degree _ _ hu,sub_add_cancel]
  have equal : lovasz (d+m) w = lovasz p w :=
    (fin.lovasz_mono (eq _ .bot) (eq _ .top) fun t => (eq _ (hw t)).le).antisymm
      (fin.lovasz_mono (eq _ .bot).symm (eq _ .top).symm fun t => (eq _ (hw t)).ge)
  rw [fin.lovasz_add,show lovasz m w = c * w.mean from lovasz_const_mul _ _ _] at equal
  change -lovasz d w = -lovasz p w + c * w.mean
  linarith only [equal]

variable {q : ℕ → ℝ≥0} {x : Ultrapower A.M.Filtration} {b : ℝ}
    {R : ℕ} {w : ℕ → A.M.Filtration}

theorem cost_gap (large : Tendsto q (hyperfilter ℕ) atTop)
    (h : IsDefinableApproximation (A := X₀) R x w) :
    Tendsto (fun k => Rate.cost X₀ q w k - Rate.cost Y₀ q w k) (hyperfilter ℕ) (𝓝 0) := by
  have err := (h.represents.tendsto_mean.const_mul (c:ℝ)).div_atTop
    (NNReal.tendsto_coe_atTop.mpr large)
  refine err.congr fun k => ?_
  have eq := height_gap A c (w k) (h.hasIntegerJumps k).isFinite (h.stepsIn k)
  simp only [Rate.cost]
  erw [RealFiltration.mean_smul,NNReal.coe_inv,NNReal.coe_natCast]
  change _ = (dimensionHeight A c).height _ / _ - (projectionHeight A c).height _ / _
  rw [eq,← sub_div,add_sub_cancel_left]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  change c * ((k.factorial : ℝ)⁻¹ * (w k).mean) * (q k : ℝ)⁻¹ =
    (c:ℝ) * (w k).mean * ((q k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹)
  ac_rfl

/-- Closure of the attainable bounds is essential. -/
theorem equal_rates (large : Tendsto q (hyperfilter ℕ) atTop) :
    Rate.At (X := X₀) q x b ↔ Rate.At (X := Y₀) q x b := by
  constructor
  · refine fun h => closure_minimal ?_ isClosed_closure h
    rintro ⟨u,a⟩ ⟨r,v,model,le⟩
    have err := cost_gap A c large model
    apply Rate.of_larger (X := Y₀) (x := u) (a := a) (q := q)
    intro d lt
    refine Rate.of_mem ⟨r,v,⟨model.toIsIntegralApproximation,model.stepsIn⟩,?_⟩
    filter_upwards [le,err.eventually_const_lt (sub_neg.mpr lt)] with k hk he
    change Rate.cost X₀ q v k ≤ a at hk
    linarith only [hk,he]
  refine fun h => closure_minimal ?_ isClosed_closure h
  rintro ⟨u,a⟩ ⟨r,v,model,le⟩
  have first : IsDefinableApproximation (A := X₀) r u v :=
    ⟨model.toIsIntegralApproximation,model.stepsIn⟩
  have err := cost_gap A c large first
  apply Rate.of_larger (X := X₀) (x := u) (a := a) (q := q)
  intro d lt
  refine Rate.of_mem ⟨r,v,first,?_⟩
  filter_upwards [le,err.eventually_lt_const (sub_pos.mpr lt)] with k hk he
  change Rate.cost Y₀ q v k ≤ a at hk
  linarith only [hk,he]

theorem equal_height_bounds :
    HeightLE (X := X₀) x b ↔ HeightLE (X := Y₀) x b := by
  refine (Rate.factorial (X := X₀) x b).symm.trans (Iff.trans ?_ (Rate.factorial (X := Y₀) x b))
  exact equal_rates A c (NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_factorial_hyperfilter))

end JetGeometry
