import ProjectionPullback

/-!
# Which distinctions survive pullback?

Every pairing between a filtration of finite degree and a
point of the closed cone is unchanged. Pullback also reflects
membership in the closed cone, even when infinitely many base
points have no rational preimage.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter MetricLatticeHom
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {φ : RationalMap F} {Ω H : LimitBundleFiltration A}

private theorem observed_hn (esc : Tendsto φ cofinite cofinite)
    (finite : Ω.HasFiniteDegree) {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → A) :
    ⟪Ω.pullback φ,(hnFiltration ν z).pullback φ⟫ = ⟪Ω,hnFiltration ν z⟫ := by
  have contract : IsNormPreservingContraction (fun a : LimitBundleFiltration A => a.pullback φ) :=
    isNormPreservingContraction_mapUltralimit (Subbundle.pullback φ)
  refine le_antisymm ?_ (contract.inner_le_inner_map Ω _)
  let h := hnFiltration ν z
  let t := (Nat.card I + 1 : ℝ≥0)⁻¹
  have pos : 0 < (t : ℝ) := by unfold t; positivity
  have scale : t * Nat.card I ≤ 1+t := le_add_right (inv_mul_le_one_of_le₀ le_self_add zero_le)
  have lim := (response_pairing ν z finite scale).2.comp esc
  refine le_of_mul_le_mul_left (ge_of_tendsto lim ?_) pos
  filter_upwards [esc.eventually (Set.finite_range ν).eventually_cofinite_notMem] with s off
  obtain ⟨m,mp,_,order⟩ := finite_order A esc s
  let y := h.fibre (φ s)
  have hit : ((m*t : ℝ≥0) : ℝ) * ‖h.pullback φ‖^2 ≤
      localParabolicDegree s ((m*t : ℝ≥0) • y) (h.pullback φ) := by
    rw [← smul_smul,local_pullback order,norm_pullback,NNReal.coe_mul,NNReal.coe_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (adelic_full_contact z off scale) (by positivity)
  have le := pairing_le_local (Ω.pullback φ) (by rw [norm_pullback]; exact norm_fibre ..) hit
  rw [← smul_smul,local_pullback order,NNReal.coe_mul,NNReal.coe_natCast,mul_assoc] at le
  exact le_of_mul_le_mul_left le (by positivity)

/-- Compare one general input with any test in the closed cone.
The input itself only needs a finite degree bound. -/
theorem pullback_observation (esc : Tendsto φ cofinite cofinite)
    (finite : Ω.HasFiniteDegree) (member : H ∈ hnClosure A) :
    ⟪Ω.pullback φ,H.pullback φ⟫ = ⟪Ω,H⟫ := by
  have contract : IsNormPreservingContraction (fun a : LimitBundleFiltration A => a.pullback φ) :=
    isNormPreservingContraction_mapUltralimit (Subbundle.pullback φ)
  have cont := (LipschitzWith.mk_one contract.dist_le).continuous
  refine le_antisymm ?_ (contract.inner_le_inner_map Ω H)
  refine closure_minimal ?_ (isClosed_le
    (f := fun a : LimitBundleFiltration A => ⟪Ω.pullback φ,a.pullback φ⟫) (g := fun a => ⟪Ω,a⟫)
    ((show Continuous (fun y => ⟪Ω.pullback φ,y⟫) by fun_prop).comp cont) (by fun_prop)) member
  rintro _ ⟨I,fin,ν,z,c,rfl⟩
  let h := hnFiltration ν z
  change ⟪Ω.pullback φ,(c • h).pullback φ⟫ ≤ ⟪Ω,c • h⟫
  rw [show (c • h).pullback φ = c • h.pullback φ from contract.map_smul c h,
    CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right]
  exact mul_le_mul_of_nonneg_left (observed_hn esc finite ν z).le c.coe_nonneg

/-- Finite pullback cannot turn a filtration outside the cone
into a member, even if it loses information at fixed points. -/
theorem pullback_mem_iff (esc : Tendsto φ cofinite cofinite) (finite : Ω.HasFiniteDegree) :
    Ω.pullback φ ∈ hnClosure A ↔ Ω ∈ hnClosure A := by
  refine ⟨fun cover => ?_,hn_pullback_mem esc⟩
  obtain ⟨P,⟨base,eq,_⟩,_⟩ := projection_exists Ω
  have self : IsGradientOn (hnClosure A) (fun H => ⟪Ω.pullback φ,H⟫) (Ω.pullback φ) :=
    ⟨cover,fun _ _ => le_rfl,(inner_self _).ge⟩
  have same := congrArg (fun a : LimitBundleFiltration A => ‖a‖)
    ((projection_pullback esc finite base).unique self)
  rw [norm_pullback,norm_pullback] at same
  have zero : dist Ω P ^ 2 = 0 := by rw [same] at eq; linarith
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp zero)).symm ▸ base.mem

end JetGeometry
