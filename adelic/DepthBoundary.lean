import PrimeBoundary

/-!
# No uniform bound on the depth

Every fixed depth interval misses a pair of centered weights
at a fixed positive distance. The pair can depend on the
interval. The example concerns the second argument of the
local pairing. The first argument is arbitrary.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

open HeightGeometry

theorem bounded_depth (A : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    (R : ℝ≥0) :
    ∃ y z : A, IsCentered y ∧ IsCentered z ∧ HeightLE (y ∔ z) 0 ∧
      const y ∈ heightClosure A ∧ const z ∈ heightClosure A ∧
      ‖y‖^2 = Real.log v.p ∧ ‖z‖^2 = Real.log v.p ∧
      dist y z ^ 2 = 2 * Real.log v.p ∧
      ∀ r : ℝ≥0, r ≤ R → v.pairing.SamePairing (r • y) (r • z) := by
  obtain ⟨n,hn⟩ := exists_nat_ge R
  obtain ⟨_,_,x,U,_,_,_,_,_,hu,hx,hU,_,many⟩ := centered_periods A v
  obtain ⟨y,z,cy,cz,_,_,eq,hy,hz,ly,lz⟩ := many n
  have first : ‖y‖^2 = Real.log v.p := by rw [hy,hx]
  have second : ‖z‖^2 = Real.log v.p := by rw [hz,hx]
  refine ⟨y,z,cy,cz,eq.symm ▸ hu,
    (height_constant_iff y).mpr (centered_height_closure y),
    (height_constant_iff z).mpr (centered_height_closure z),first,second,?_,?_⟩
  · rw [← eq,norm_coneAdd_sq,first,second] at hU
    rw [dist_sq_eq,first,second]
    linarith only [hU]
  intro r le u
  have l := shallower (v := v) hy (s := n) (by simpa using ly n le_rfl) (le.trans hn)
  have h := shallower (v := v) hz (s := n) (by simpa using lz n le_rfl) (le.trans hn)
  exact (l u).trans (h u).symm

end JetGeometry
