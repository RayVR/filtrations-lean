import FreshVariable

/-!
# A single uniform residue works at all depths in any neighbourhood

For each generated weight the choice of residue is independent
of the distance and the depth. At every positive distance there
are centered points with a lower bound linear in depth.
The perturbed point may depend on the depth.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
open EntropyCone Metric
local notation "path" => (fun u => ofConst U (X.filtration u) : _ → X)

theorem move_period (v : V) (j : LocalPerm) {y x : X} (t : ℝ≥0)
    (same : v.pairing.SamePairing (t • y) (t • x)) :
    v.pairing.SamePairing (t • (j • y)) (t • (j • x)) := by
  intro w
  rw [← smul_comm j t,← smul_comm j t,← smul_inv_smul j w,pairing_localPerm_smul,
    pairing_localPerm_smul,same]

theorem residue_perturbation (v : V)
    {p : ℝ≥0 → X} (hp : IsGeneratedPath path p) :
    ∃ R : (SampleSpace → Unit → ZMod (v.p ^ 1)), Uniform R ∧ ∀ (r : ℝ≥0) (n : ℕ),
      ∃ w : X, IsCentered w ∧
        dist (p 1) w = (r:ℝ) * Real.sqrt (Real.log v.p) ∧
        v.normalizedLogNorm * ((n:ℝ) * ((r:ℝ) * (Real.log v.p / 2))) ≤
          contact v w (info X R) n := by
  obtain ⟨E,R,unif,hr,dep,many⟩ := period_gap X v
  obtain ⟨j,drop,zero⟩ := fresh_variable unif.dependsOnFinite hp
  have base : IsCentered (p 1) := ⟨show p 1 ∈ centeredPoints path from
    subset_closure ⟨p,hp,rfl⟩⟩
  refine ⟨j • R,hr.smul j,?_⟩
  intro r n
  obtain ⟨y,cy,dy,nor,gap,same⟩ := many n
  have read := dy.smul j
  have orth := zero _ inferInstance read
  have moved : ‖j • y‖ ^ 2 = Real.log v.p := by rw [norm_group_smul,nor]
  have small : ⟪j • y,j • info X R⟫ ≤ Real.log v.p / 2 := by rw [inner_group_smul]; exact gap
  refine ⟨p 1 ∔ r • (j • y),inferInstance,?_,?_⟩
  · rw [dist_self_coneAdd,CatZeroCone.norm_smul,← moved,Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  rw [← smul_info j hr.dependsOnFinite]
  simpa only [NNReal.coe_natCast] using
    translated_contact v (dep.smul j) read moved small n (move_period v j n same) r drop orth

end JetGeometry
