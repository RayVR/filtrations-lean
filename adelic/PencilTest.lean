import TaylorClosure
import ProjectiveDistances
import New.Lift.FullNorm.Main
import TaylorPairing

/-!
# A sharp test at one point

A degree-one pencil has mutually orthogonal fibres. Freeze its
value at any point to form a constant filtration. The two agree
at that point and have zero global inner product. A local test
on the constant gives the largest possible answer there and
zero everywhere else.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

theorem constant_mem (z : A) : const z ∈ hnClosure A := by
  let ν : Unit ↪ OnePoint F := ⟨fun _ => .infty,Function.injective_of_subsingleton _⟩
  exact subset_closure ⟨Unit,inferInstance,ν,fun _ => z,1,by rw [one_smul,hnFiltration_punit]⟩

/-- The interval (d,2d] has length d and logarithmic measure log 2.
It changes the degree without changing any fibre distance. -/
theorem orthogonal_curve (A : FiltrationCone F) {d : ℝ} (pos : 0 < d) :
    ∃ Ω ∈ hnClosure A, Ω.HasFiniteDegree ∧ Ω.degree = d ∧ ‖Ω‖^2 = Real.log 2 ∧
      (∀ s t : OnePoint F, s ≠ t → ⟪Ω.fibre s,Ω.fibre t⟫ = 0) ∧
      ∃ u : A, d + ⟪Ω,const u⟫ ≤ localParabolicDegree .infty u Ω := by
  let θ := window 1 d (2*d)
  let a := fun _ : Unit => θ
  have period : IsPeriodSum 2 1 θ := by
    simpa [θ] using isPeriodSum_period (by decide : Nat.Prime 2) pos 1
  have inside : ∀ k, (a k).IsSupportedIn θ := fun _ => period.eq_one
  have compact : IsCompactlySupported (fun _ : Unit ⊕ Unit => θ) :=
    ⟨pos,fun _ => isSupportedIn_window 1 d (2*d)⟩
  obtain ⟨V,_,large,_⟩ := exists_independent_of_eventually
    (DependsOnFinite.const (0 : Unit ⊕ Unit → 𝓞 F)) (eventually_hasFullNorm (A := A) compact)
  have chain : ∀ k, Interlaced (a k) ((0 : Unit → DigitProfile) k) :=
    fun _ => ⟨zero_le,fun j μ => by simp [a,θ,window_apply]⟩
  obtain ⟨unique,data⟩ := pencil large inside chain
  obtain ⟨Ω,curve⟩ := unique.exists
  let s : ℕ ↪ OnePoint F := ⟨fun n => (n : F),
    OnePoint.coe_injective.comp Nat.cast_injective⟩
  have deg : Ω.degree = d := by
    rw [(data Ω curve).1]
    simp [PolynomialCoords.orbitDegreeBound,Fintype.sum_sum_type,a,θ,
      first_weight pos (show d ≤ 2*d by linarith),
      show lebesgueWeight 0 = 0 from by simp [lebesgueWeight]]
    ring
  have size : ‖Ω‖^2 = Real.log 2 := by
    rw [curve.norm_eq,profileNorm_sq,profileInner_sumElim,profileInner_eq_profileMass inside]
    simp [profileMass,a,period.logMass_eq]
  refine ⟨Ω,(jet_reconstruction curve s).1,curve.toMeetsConditions.finite,deg,size,
    projective_orthogonal large inside curve,?_⟩
  have support : ∀ k, (Sum.elim a (0 : Unit → DigitProfile) k).IsSupportedIn θ :=
    Sum.rec inside fun _ => by simp [IsSupportedIn]
  obtain ⟨degree,u,b,test,pay⟩ := supported_pole_contact large support
    (P := linearPolynomialCoords Unit) (.linear curve.interlaced)
    curve.toMeetsConditions curve.norm_eq
  have value := pay.trans (exact_contact curve.toMeetsConditions degree test)
  rw [← degree,deg,OnePoint.map_infty] at value
  exact ⟨u,value⟩

/-- The discrepancy can occur at any prescribed point.
Both filtrations belong to the closed cone and have finite degree. -/
theorem one_point_test [DecidableEq (OnePoint F)] (A : FiltrationCone F) (r : OnePoint F) :
    ∃ Ω ∈ hnClosure A, Ω.HasFiniteDegree ∧ Ω.degree = 1 ∧ ‖Ω‖^2 = Real.log 2 ∧
      let Z := const (Ω.fibre r)
      Z ∈ hnClosure A ∧ Z.HasFiniteDegree ∧ Z.fibre r = Ω.fibre r ∧ ‖Z‖ = ‖Ω‖ ∧
      ⟪Ω,Z⟫ = 0 ∧ dist Ω Z ^ 2 = 2 * Real.log 2 ∧
      ∀ (s : OnePoint F) (t : ℝ≥0), localParabolicDegree s (t • Ω.fibre s) Z =
        if s = r then t * Real.log 2 else 0 := by
  obtain ⟨Ω,mem,finite,deg,size,apart,_⟩ := orthogonal_curve A one_pos
  let Z := const (Ω.fibre r)
  have same : ‖Z‖ = ‖Ω‖ := (norm_const _).trans (norm_fibre ..)
  have zero : ⟪Ω,Z⟫ = 0 := by
    refine tendsto_nhds_unique (closure_inner (X := A) (by
      intro I _ ν z s off t le
      exact adelic_full_contact z off le) mem (constant_mem (Ω.fibre r)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_cofinite_ne r] with s ne
    change 0 = ⟪Ω.fibre s,(const (Ω.fibre r)).fibre s⟫
    rw [fibre_const,apart s r ne]
  refine ⟨Ω,mem,finite,deg,size,constant_mem _,hasFiniteDegree_const _,fibre_const ..,
    same,zero,?_,fun s t => ?_⟩
  · rw [dist_sq_eq,same,zero,size]
    ring
  rw [localParabolicDegree_const,CatZeroCone.inner_smul_left]
  split
  next eq => rw [eq,inner_self,norm_fibre,size]
  next ne => rw [apart s r ne,mul_zero]

end JetGeometry
