import SplitScale
import ComparisonGeometry

/-!
# A different linear change of variables at each stage

The public naturality theorem applies at each integer stage.
The induced action on the full ultrapower therefore preserves
all marked fibres and their norms. No bound on the entries
of the changes of variables is required.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  WeightCone Filter Topology ValuedModule RankModule RealFiltration
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [Infinite F] {M : RankModule F}
  {A C D : M.Sub Unit} {ι : Type} [Fintype ι]

local notation "U" => Ultrapower M.Filtration
local notation "act" => (fun f : ℕ → M.Hom M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))

omit [Infinite F] in
theorem actions_represent (f : ℕ → M.Hom M) {x : ℕ → M.Filtration} {y : U}
    (hx : Represents x y) :
    Represents (fun k => (x k).map (f k).subspaceHom) (act f y) :=
  hx.map (K := 1) (fun k => (isConeEmbedding_map _ (f k).app_inf).isometry.lipschitzWith)
    fun _ => RealFiltration.map_zero _

omit [Infinite F] in
theorem actions_norm (f : ℕ → M.Hom M) (x : U) : ‖act f x‖ = ‖x‖ := by
  have left := (actions_represent f x.represents_out).tendsto_norm
  exact tendsto_nhds_unique left (x.represents_out.tendsto_norm.congr fun k =>
    (isConeEmbedding_map _ (f k).app_inf).norm_map _ |>.symm)

theorem actions_fibre (f : ℕ → M.Hom M) (ν : ι ↪ OnePoint F) (z : ι → U) (s : OnePoint F) :
    (hnFiltration ν (fun i => act f (z i))).fibre s = act f ((hnFiltration ν z).fibre s) := by
  classical
  have identity : (RationalMap.mobius 1).HasFibres ν ν id 1 :=
    RationalMap.hasFibres_mobius 1 fun _ => one_smul ..
  choose x R model using fun i => exists_isIntegralApproximation (z i)
  have lift {Y : ℕ → M.Filtration} {y : U} {r : ℕ → ℕ}
      (hy : IsIntegralApproximation (scale U) y Y r) :
      IsIntegralApproximation (scale U) (act f y)
        (fun k => (Y k).map (f k).subspaceHom) r :=
    ⟨fun k => (hy.hasIntegerJumps k).map _,(actions_represent f hy.represents).congr
      (.of_forall fun _ => RealFiltration.map_smul ..)⟩
  have left := isIntegralApproximation_limitFibre ν s (z := fun i => act f (z i))
    (fun i => lift (model i))
  have right := lift (isIntegralApproximation_limitFibre ν s model)
  rw [fibre_eq_limitFibre,fibre_eq_limitFibre]
  refine left.represents.unique right.represents fun k => ?_
  have eq := fibre_harderNarasimhanFiltration_naturality (fun i => (model i).hasIntegerJumps k)
    s (f k) identity
  simpa using congrArg ((scale U k : ℝ≥0)⁻¹ • ·) eq

theorem actions_marked (f : ℕ → M.Hom M) (ν : ι ↪ OnePoint F) (z : ι → U) :
    ‖hnFiltration ν (fun i => act f (z i))‖ = ‖hnFiltration ν z‖ := by
  rw [← norm_fibre _ (.infty : OnePoint F),actions_fibre,actions_norm,norm_fibre]

variable (h : IsCompl A D) (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
local notation "changeAt" => (fun k => splitScale h (t k) (ht k))

omit [Infinite F] in
private theorem inverse_actions :
    Function.LeftInverse
      (act (fun k => splitScale h (t k)⁻¹ (inv_ne_zero (ht k))))
      (act changeAt) := by
  intro x
  have hx := actions_represent changeAt x.represents_out
  refine (actions_represent _ hx).unique x.represents_out fun k => ?_
  exact RealFiltration.ext fun _ => splitScale_inverse h (ht k) _

/-- The change of variables acts on the whole cone. -/
def splitEquiv : U ≃ U where
  toFun := act changeAt
  invFun := act (fun k => splitScale h (t k)⁻¹ (inv_ne_zero (ht k)))
  left_inv := inverse_actions h t ht
  right_inv := by
    have rev := inverse_actions h (fun k => (t k)⁻¹) (fun k => inv_ne_zero (ht k))
    simpa [Function.RightInverse] using rev

omit [Infinite F] in
theorem splitEquiv_flag (y : M.Filtration) (a : ℝ) (cut : y.step a = A) :
    splitEquiv h t ht (ofConst _ y) = ofConst _ y := by
  refine (actions_represent changeAt (Represents.const y)).unique (Represents.const y) fun k => ?_
  refine RealFiltration.ext fun b => splitScale_fixed h (ht k) ?_
  rw [← cut]
  exact (le_total a b).imp (fun u => y.antitone_step u) (fun u => y.antitone_step u)

omit [Infinite F] in
theorem splitEquiv_indicator (C : M.Sub Unit) :
    Represents (fun k => indicator ((splitScale h (t k) (ht k)).app C))
      (splitEquiv h t ht (ofConst _ (indicator C))) :=
  (actions_represent changeAt (Represents.const (indicator C))).congr
    (.of_forall fun _ => RealFiltration.map_indicator ..)

end JetGeometry
