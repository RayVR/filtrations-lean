import HeightCriterion
import CenteredFibres

/-!
# All fibres, including the original marks

The operations away from the marks suffice to control every
fibre. Use samples that avoid the target, then take the limit.
At a marked point the result concerns the closed domain. It
does not assert a finite bound there.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

theorem height_smul {x : A} (h : x ∈ closure {u : A | ∃ b, HeightLE u b}) (t : ℝ≥0) :
    t • x ∈ closure {u : A | ∃ b, HeightLE u b} :=
  map_mem_closure (f := fun y : A => t • y) (by fun_prop) h
    fun _ h => height_smul_finite h t

private theorem off_mark_height {ν : I ↪ OnePoint F} {z : I → A} {p : OnePoint F}
    (off : p ∉ Set.range ν) (hz : ∀ i, z i ∈ closure {u : A | ∃ b, HeightLE u b}) :
    (hnFiltration ν z).fibre p ∈ closure {u : A | ∃ b, HeightLE u b} := by
  have all : z ∈ closure (Set.univ.pi fun _ => {u : A | ∃ b, HeightLE u b}) :=
    mem_closure_pi.mpr fun i _ => hz i
  exact map_mem_closure (f := fun y : I → A => (hnFiltration ν y).fibre p)
    (by fun_prop) all fun _ h => finite_height_fibre off (fun i => h i trivial)

/-- No exceptional points remain. -/
theorem height_evaluation (h : Ω ∈ heightClosure A) (s : OnePoint F) :
    Ω.fibre s ∈ closure {u : A | ∃ b, HeightLE u b} := by
  let D := {u : A | ∃ b, HeightLE u b}
  refine closure_minimal (t := {a : LimitBundleFiltration A | a.fibre s ∈ closure D}) ?_
    (isClosed_closure.preimage (continuous_fibre s)) h
  rintro _ ⟨J,f,ν,z,c,hz,rfl⟩
  refine propagate_fibres (C := closure D) isClosed_closure
    (fun a _ h => height_smul h a) (fun off h => off_mark_height off h)
    (Ω := c • hnFiltration ν z) (subset_closure ⟨J,f,ν,z,c,rfl⟩) ?_ s
  refine (Set.finite_range ν).eventually_cofinite_notMem.frequently.mono fun t off => ?_
  rw [fibre_smul]
  exact subset_closure (height_smul_finite (finite_height_fibre off hz) _)

/-- For an object in the closed cone the same condition on
infinitely many fibres already implies it at every point. -/
theorem height_equivalence (h : Ω ∈ hnClosure A) :
    Ω ∈ heightClosure A ↔ ∀ s, Ω.fibre s ∈ closure {u : A | ∃ b, HeightLE u b} :=
  ⟨height_evaluation,fun all => height_of_fibres h (Eventually.of_forall all).frequently⟩

theorem height_hn_all (ν : I ↪ OnePoint F) {z : I → A}
    (hz : ∀ i, z i ∈ closure {u : A | ∃ b, HeightLE u b}) (s : OnePoint F) :
    (hnFiltration ν z).fibre s ∈ closure {u : A | ∃ b, HeightLE u b} :=
  height_evaluation (by simpa only [one_smul] using height_ray ν hz 1) s

/-- Every marked value of an object in this domain can be
distinguished with the single fixed prime. -/
theorem prime_at_mark (left : Ω ∈ heightClosure A) (right : Ψ ∈ heightClosure A)
    (v : HeightOneSpectrum (𝓞 F)) (s : OnePoint F) :
    Tendsto (fun r : ℝ≥0 => v.pairing.pair (Ω.fibre s) (r • Ψ.fibre s) / r) atTop
      (𝓝 ⟪Ω.fibre s, Ψ.fibre s⟫) :=
  HeightGeometry.recover_closure (fun _ => v) id
    ((tendsto_const_mul_atTop_of_pos v.normalizedLogNorm_pos).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id))
    (height_evaluation left s) (height_evaluation right s)

end JetGeometry
