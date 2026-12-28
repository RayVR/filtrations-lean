import ScaledBoxes

/-!
# The degree of a rational graph in the unit box

Use the map x ↦ (p x, d x). If every row has mass at
most d, the first block requires no larger box than the
second. Projection and inclusion give opposite bounds
which agree. The auxiliary height disappears.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] {U : A.M.Sub J}
open AdelicModel Tensor
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)

variable [DecidableEq J] (p : Matrix I J (𝓞 F)) (d : ℕ+)
local notation "b(" a ")" => (a • (1 : Matrix J J (𝓞 F)))
local notation "π₀" => (Matrix.fromCols (0 : Matrix J I (𝓞 F)) (1 : Matrix J J (𝓞 F)))

/-- The integral matrix whose image is the graph of p / d over its domain. -/
def graphMatrix := p.fromRows b((d:𝓞 F))

omit [NumberField F] in
theorem graph_projection :
    π₀ * graphMatrix p d = b((d:𝓞 F)) := by
  simp [graphMatrix,fromCols_mul_fromRows]

theorem graph_injections (U : A.M.Sub J) :
    U.infKer K(graphMatrix p d) = ⊥ ∧
      (U.map K(graphMatrix p d)).infKer K(π₀) = ⊥ ∧
      dim (U.map K(graphMatrix p d)) = dim U := by
  obtain ⟨g,t,_,r⟩ := left_inverse A _ _ _ (graph_projection p d) U
  exact ⟨g,t,r⟩

omit [DecidableEq J] in
private theorem push_unit (hU : IsDefinableFrom A.steps U) (inj : U.infKer K(p) = ⊥)
    {b : ℝ} (hb : 0 < b) (bound : ∀ i, mass (p i) ≤ b) :
    A.boxDeg 0 U + cost A p U ≤ A.boxDeg 0 (U.map K(p)) + Real.log b * dim U := by
  have r := dim_map_add_dim_infKer K(p) U
  rw [inj,dim_bot,add_zero] at r
  have k := push_scaled A p 1 hU inj (l := 0) (q := fun _ => Real.log b)
    (fun i => by simpa [Real.exp_log hb,mass] using bound i)
  rw [AdelicModel.boxDeg_const (hU.map K(p)),r] at k
  simpa using k

/-- The drop in the unit-box degree under passage to the graph. -/
def graphDrop (U : A.M.Sub J) :=
  A.boxDeg 0 U - A.boxDeg 0 (U.map K(graphMatrix p d))

theorem graph_degree (h : IsDefinableFrom A.steps U)
    (bound : ∀ i, mass (p i) ≤ (d:ℝ)) :
    graphDrop A p d U = Real.log d * dim U - cost A (graphMatrix p d) U := by
  obtain ⟨inj,back,eq,_⟩ := left_inverse A _ _ _ (graph_projection p d) U
  have low := push_unit A (graphMatrix p d) h inj (b := d) (by positivity) (by
    rintro (i|j)
    · exact bound i
    change mass (b((d:𝓞 F)) j) ≤ _
    rw [mass_natCast_smul,mass_one,mul_one])
  have high := push_unit A π₀ (h.map _) back zero_lt_one (by intro j; simp)
  rw [eq,Real.log_one,zero_mul,add_zero] at high
  have e := cost_product A (graphMatrix p d) π₀ h back
  rw [graph_projection,scalar_cost A d h] at e
  unfold graphDrop
  linarith only [low,high,e]

end HeightGeometry.Tower
