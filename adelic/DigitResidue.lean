import Height

/-!
# A full period over a prescribed residue

Fix two independent uniform residues R and T. Use their
least representatives to form R + p T. Each first-digit
period of that integer completes the information in R
to the information in the pair. Up to the start of the
period, its local pairing agrees with that of R.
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

variable (X) in
theorem digit_over_residue (v : V)
    {R T : SampleSpace → Unit → ZMod (v.p ^ 1)}
    (hr : Uniform R) (hu : Uniform T) (ind : Independent T R) {a : ℝ} (ha : 0 < a) :
    let B := boxRep (SplittingHoms.intCoordinates F Unit).basis (q := v.p ^ 1)
    let W := B ∘ R + (v.p ^ 1) • (B ∘ T)
    let f := fun _ : Unit => window 1 a (v.p * a)
    let C := SplittingHoms.intCoordinates F Unit
    let y := X.digitPoint f (C ∘ W)
    X.HasFullNorm f (C ∘ W) ∧
      ‖y‖ ^ 2 = Real.log v.p ∧
      y ∔ info X R = info X T ∔ info X R ∧
      ⟪info X R,y⟫ = 0 ∧
      ∀ t : ℝ≥0, (t:ℝ) ≤ a →
        v.pairing.SamePairing (t • y) (t • info X R) := by
  intro B W f C y
  have hp := v.prime_p
  have : Fact v.p.Prime := ⟨hp⟩
  have localT : UniformMod (v.p ^ 1) (B ∘ T) R :=
    uniformMod_boxRep C.basis hu ind
  have localR : UniformMod (v.p ^ 1) (B ∘ R) :=
    uniformMod_boxRep C.basis hr hr.dependsOnFinite.independent_unit
  have flat : UniformMod (v.p ^ 1) W :=
    localR.add_smul_self localT.dependsOnFinite
  have period := isPeriodSum_period hp ha 1
  have full : X.HasFullNorm f (C ∘ W) := period.hasFullNorm_hom flat
  have norm : ‖y‖ ^ 2 = Real.log v.p := by
    rw [show ‖y‖ ^ 2 = _ from full.norm_sq_eq,
      profileInner_eq_profileMass fun _ => period.eq_one]
    simp [profileMass,period.logMass_eq]
  have sum : y ∔ info X R = info X T ∔ info X R := by
    have move := SplittingHoms.digitPoint_add_smul_coneAdd_info
      (X := X) (C := C) (T := B ∘ R) (period.hasFullNorm_hom localT)
      (ind.comp_left B) (.comp_left .rfl B) (q := v.p ^ 1) (pow_ne_zero _ hp.ne_zero)
      (fun _ => period.le_one)
    rw [period.digitPoint_eq_info hu] at move
    exact move
  refine ⟨full,norm,sum,?_,?_⟩
  · have eq := congrArg (fun u : X => ‖u‖ ^ 2) sum
    have nt : ‖info X T‖ ^ 2 = Real.log v.p := by
      simpa [Nat.card_fun] using (hu.norm_info_sq (X := X))
    have orth : ⟪info X T,info X R⟫ = 0 :=
      ind.inner_eq_zero dependsOnVar_info dependsOnVar_info
    rw [norm_coneAdd_sq,norm_coneAdd_sq,norm,nt,orth,CatZeroCone.inner_comm y] at eq
    linarith only [eq]
  intro t le
  have low : coordMod C.basis (v.p ^ 1) ∘ W = R := by
    funext ω
    simp only [W,B,C,comp_apply,Pi.add_apply,Pi.smul_apply,coordMod_add_smul,coordMod_boxRep]
  have same : v.pairing.SamePairing (t • y) (t • info X (coordMod C.basis (v.p ^ 1) ∘ W)) :=
    period_pair X v flat ha le
  rw [low] at same
  exact same

end JetGeometry
