import RetractionLimit
import RetractionSymmetry

/-!
# Two different limits

A window on one digit can keep the retraction at the
low residue up to any prescribed depth. It tends to the
midpoint. Outside the closure of points of finite height
the image can stay at a different point for every depth.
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

variable (X) in
theorem digit_retraction (v : V)
    {R T : SampleSpace → Unit → ZMod (v.p ^ 1)}
    (hr : Uniform R) (hu : Uniform T) (ind : Independent T R) {a : ℝ} (ha : 0 < a) :
    let B := boxRep (SplittingHoms.intCoordinates F Unit).basis (q := v.p ^ 1)
    let W := B ∘ R + (v.p ^ 1) • (B ∘ T)
    let f := fun _ : Unit => window 1 a (v.p * a)
    let C := SplittingHoms.intCoordinates F Unit
    let y := X.digitPoint f (C ∘ W)
    let x := info X R
    let m := (1/2 : ℝ≥0) • (info X (pair T R))
    (∀ t : ℝ≥0, 0 < t → (t:ℝ) ≤ a → R₀ v t y = x) ∧
      P₀ y = m ∧ dist x m ^ 2 = Real.log v.p / 2 ∧
      Tendsto (fun t : ℝ≥0 => R₀ v t y) atTop (𝓝 m) ∧
      (∀ (α : Type) (G : SampleSpace → α), DependsOnVar y G → condProj G x = x) ∧
      ∀ c : ℝ, HeightLE y c → ∀ t : ℝ≥0, 0 < t →
        v.normalizedLogNorm * t * dist (R₀ v t y) m ^ 2 ≤ 2 * c := by
  intro B W f C y x m
  obtain ⟨_,ny,sum,_,same⟩ := digit_over_residue X v hr hu ind ha
  obtain ⟨_,_,_,_,_,_,total,_,D,_⟩ := digit_envelope X v hr hu ind ha
  have cy : IsCentered y := by unfold y; infer_instance
  have eq : y ∔ x = info X (pair T R) := by rw [info_pair ind]; exact sum
  have hx : HeightLE x 0 := heightLE_info_zero R
  have nx : ‖x‖ ^ 2 = Real.log v.p := by simpa [Nat.card_fun] using (hr.norm_info_sq (X := X))
  have norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (CatZeroCone.norm_nonneg _)
    (CatZeroCone.norm_nonneg _)).mp (ny.trans nx.symm)
  let s : ℝ≥0 := ⟨a,ha.le⟩
  have hs : 0 < s := NNReal.coe_pos.mp ha
  have mid : P₀ y = m := (period_nearest v hs hx (same s le_rfl) total norm).trans
    (congrArg (fun z : X => (1/2 : ℝ≥0) • z) eq)
  refine ⟨fun t ht le => local_zero_period v ht hx (same t le),mid,?_,?_,?_,?_⟩
  · have pos := Real.log_pos (show 1 < (v.p:ℝ) by exact_mod_cast v.prime_p.one_lt)
    have distEq : dist y x = Real.sqrt (2 * Real.log v.p) := D
    unfold m
    rw [← eq,coneAdd_comm,half_to_sum,dist_comm x y,distEq,div_pow,Real.sq_sqrt (by positivity)]
    ring
  · rw [← mid]
    exact local_limit_centered (fun _ => v) id
      ((tendsto_const_mul_atTop_of_pos v.normalizedLogNorm_pos).mpr
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)) y
  · exact fun _ _ h => (period_measurable v hs hx (same s le_rfl) h).condProj_eq_self
  intro c bound t ht
  have reads : W.FactorsThrough (pair T R) := by
    intro ω τ agree
    have hR := factorsThrough_pair_right T R agree
    have hT := factorsThrough_pair_left T R agree
    simp only [W,Pi.add_apply,Pi.smul_apply,comp_apply,hR,hT]
  have known : DependsOnVar y (pair T R) := dependsOnVar_digitPoint_comp.mono reads
  have joint := ind.uniform_pair hu hr
  let n := (1/2 : ℝ≥0) • oppositeInfo X (pair T R)
  have hn : HeightLE n 0 := by
    simpa [n] using (heightLE_oppositeInfo_zero (X := X) (pair T R)).smul (1/2)
  have opp : IsOpposite (P₀ y) n := by
    rw [mid]
    exact joint.isOpposite_oppositeInfo.smul _
  have split : Splits (P₀ y) n y := by
    rw [mid]
    exact (joint.splits_oppositeInfo known).smul_pair _ _
  rw [← mid]
  exact (mul_le_mul_of_nonneg_left (local_motion_nearest v ht y)
    (mul_nonneg v.normalizedLogNorm_pos.le t.coe_nonneg)).trans
      (split_projection_cost v ht bound hn opp split)

variable (X) in
theorem constant_image_outside (v : V) :
    ∃ y x : X, y ∉ closure {u : X | ∃ a, HeightLE u a} ∧
      HeightLE x 0 ∧ x ≠ P₀ y ∧ (∀ t : ℝ≥0, 0 < t → R₀ v t y = x) := by
  obtain ⟨x,y,hx,same,_,_,pos,far⟩ := separated X v
  refine ⟨y,x,?_,hx,?_,fun t ht => local_zero_period v ht hx (same t)⟩
  · intro mem
    obtain ⟨z,⟨a,hz⟩,near⟩ := Metric.mem_closure_iff.mp mem (‖y‖/2) (half_pos pos)
    linarith only [near,far z a hz]
  intro eq
  have g := nearest_zero_gradient y
  have norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 := same_norm (v := v) (by simpa using same 1)
  rw [eq] at norm
  have zero : dist y (P₀ y) = 0 := by
    have target : dist y (P₀ y) ^ 2 = 0 := by
      rw [dist_sq_eq,g.apply_self_eq_norm_sq,norm]
      ring
    exact sq_eq_zero_iff.mp target
  linarith only [far (P₀ y) 0 g.mem,pos,zero]

end JetGeometry
