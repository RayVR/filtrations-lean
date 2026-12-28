import RetractionCost
import CenteredGrowth

/-!
# The limit at large depth

Every input has a limit at a fixed place. On the
closure of points of finite height the limit equals
nearest projection. There the finite set of places can vary if the
total weighted depth tends to infinity.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
local notation "K₀" => (Set.ofPred (fun z : X => HeightLE z 0))
local notation "R₀" v:max t:max y:max =>
  gradientOn K₀ (fun z => BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t • y) / ((t : ℝ≥0) : ℝ))
local notation "P₀" y:max => gradientOn K₀ (fun z => ⟪y,z⟫)
open Finset
local notation "L₀(" s "," t "," f "," z ")" =>
  (Finset.sum s (fun v : V => (HeightOneSpectrum.normalizedLogNorm v) *
    BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t v • f v)) / weight s t)
local notation "J₀(" s "," t "," f ")" => gradientOn K₀ (fun z => L₀(s,t,f,z))
local notation "D₀(" s "," t "," y ")" => J₀(s,t,(fun _ : V => y))

theorem local_limit_exists (v : V) (y : X) :
    ∃ x : X, HeightLE x 0 ∧ Tendsto (fun t : ℝ≥0 => R₀ v t y) atTop (𝓝 x) := by
  let f (t : ℝ≥0) := R₀ v t y
  let S := {b : ℝ | ∃ t : ℝ≥0, 0 < t ∧ ‖f t‖ ^ 2 = b}
  have ne : S.Nonempty := ⟨_,1,one_pos,rfl⟩
  have below : BddBelow S := ⟨0,by rintro _ ⟨_,_,rfl⟩; exact sq_nonneg _⟩
  have c : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε pos
    obtain ⟨_,⟨u,hu,rfl⟩,small⟩ := exists_lt_of_csInf_lt ne
      (lt_add_of_pos_right (sInf S) (pow_pos pos 2))
    have near (s t : ℝ≥0) (us : u ≤ s) (st : s ≤ t) : dist (f s) (f t) < ε := by
      have hs := hu.trans_le us
      have floor := csInf_le below (show ‖f t‖ ^ 2 ∈ S from ⟨t,hs.trans_le st,rfl⟩)
      have a := local_motion v y hu us
      have b := local_motion v y hs st
      apply lt_of_pow_lt_pow_left₀ 2 pos.le
      unfold f at *
      linarith only [b,a,small,floor,sq_nonneg (dist (R₀ v u y) (R₀ v s y))]
    refine ⟨u,fun s hs t ht => ?_⟩
    rcases le_total s t with le | le
    · exact near s t hs le
    rw [dist_comm]
    exact near t s ht le
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨x,(closed_zero X).mem_of_tendsto hx
    (.of_forall fun t => (local_zero_gradient v t y).mem),hx⟩

theorem joint_limit_finite {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    {y : X} {a : ℝ} (hy : HeightLE y a) :
    Tendsto (fun i => D₀(s i,t i,y)) l (𝓝 (P₀ y)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    large.eventually (eventually_gt_atTop (2 * ‖y‖ ^ 2 * a / ε ^ 4))] with i hp hi
  refine lt_of_pow_lt_pow_left₀ 4 pos.le (lt_of_mul_lt_mul_left ?_ hp.le)
  exact (joint_projection_cost hp hy).trans_lt ((div_lt_iff₀ (pow_pos pos 4)).mp hi)

theorem joint_limit_closure {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    {y : X} (hy : y ∈ closure {u : X | ∃ a, HeightLE u a}) :
    Tendsto (fun i => D₀(s i,t i,y)) l (𝓝 (P₀ y)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  have third : 0 < ε / 3 := by positivity
  obtain ⟨u,⟨a,hu⟩,near⟩ := Metric.mem_closure_iff.mp hy _ third
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    Metric.tendsto_nhds.mp (joint_limit_finite s t large hu) _ third] with i hp small
  refine (dist_triangle4 _ (D₀(s i,t i,u)) (P₀ u) _).trans_lt ?_
  have first := joint_zero_dist hp y u
  have last := zero_projection_dist u y
  rw [dist_comm u y] at last
  linarith only [near,first,last,small]

theorem joint_limit_centered {ι : Type*} {l : Filter ι} (s : ι → Finset V) (t : ι → V → ℝ≥0)
    (large : Tendsto (fun i => weight (s i) (t i)) l atTop)
    (y : X) [IsCentered y] :
    Tendsto (fun i => D₀(s i,t i,y)) l (𝓝 (P₀ y)) := by
  refine joint_limit_closure s t large (Metric.mem_closure_iff.mpr ?_)
  intro ε pos
  obtain ⟨z,le,hz⟩ := Metric.dense_iff.mp (finite_centered_dense X)
    ⟨y,IsCentered.mem⟩ _ pos
  exact ⟨z.val,hz,by rw [dist_comm]; exact le⟩

theorem local_limit_centered {ι : Type*} {l : Filter ι} (v : ι → V) (t : ι → ℝ≥0)
    (large : Tendsto (fun i => (v i).normalizedLogNorm * t i) l atTop)
    (y : X) [IsCentered y] :
    Tendsto (fun i => R₀ (v i) (t i) y) l (𝓝 (P₀ y)) := by
  have many := joint_limit_centered (fun i => {v i}) (fun i _ => t i)
    (l := l) (by simpa only [weight,sum_singleton] using large) y
  simpa only [joint_singleton] using many

end JetGeometry
