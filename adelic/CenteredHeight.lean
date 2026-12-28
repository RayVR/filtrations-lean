import IntegralMarks
import HeightProjection

/-!
# Every centered point lies in the closed finite-height domain

The scale is the original factorial scale throughout. A generated
path uses finitely many operations and evaluation away from the
marks, so each value has finite height. Passing to the closure
does not require a common bound on those heights.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}

theorem height_smul_finite {x : A} (h : ∃ c, HeightLE x c) (r : ℝ≥0) :
    ∃ d, HeightLE (r • x) d := by
  obtain ⟨c,h⟩ := h
  exact ⟨r*c,by simpa only [mul_zero] using h.smul r⟩

theorem generated_finite_height {x : ℝ≥0 → A}
    (h : IsGeneratedPath (fun u => ofConst (hyperfilter ℕ) (A.filtration u) : _ → A) x)
    (t : ℝ≥0) : ∃ d, HeightLE (x t) d := by
  induction h with
  | ray u =>
    have zero : HeightLE (EntropyCone.point A u) 0 := fun Λ => by
      rw [lipschitzHeight_point,mul_zero,add_zero]
    exact height_smul_finite ⟨_,zero⟩ t
  | smul c _ ih => exact height_smul_finite ih c
  | fibre off _ ih => exact finite_height_fibre off ih

theorem centered_height_closure (x : A) [IsCentered x] :
    x ∈ closure {u : A | ∃ b, HeightLE u b} := by
  have mem : x ∈ centeredPoints (fun u => ofConst (hyperfilter ℕ) (A.filtration u) : _ → A) :=
    IsCentered.mem
  refine closure_mono ?_ mem
  rintro _ ⟨y,h,rfl⟩
  exact generated_finite_height h 1

theorem closure_fixed {x : A} (mem : x ∈ closure {u : A | ∃ b, HeightLE u b}) :
    boundedPart x = x := by
  refine closure_minimal (t := {z : A | boundedPart z = z}) ?_
    (isClosed_eq continuous_boundedPart continuous_id) mem
  rintro u ⟨_,h⟩
  exact height_fixed h

theorem centered_fixed (x : A) [IsCentered x] : boundedPart x = x :=
  closure_fixed (centered_height_closure x)

theorem centered_sublinear (x : A) [IsCentered x] :
    Tendsto (fun Λ : ℝ≥0 => lipschitzHeight Λ x / (Λ : ℝ)) atTop (𝓝 0) :=
  (HeightGeometry.sublinear_iff x).mpr (centered_height_closure x)

/-- The conclusion includes every digit point. No full norm or
independence condition is required. -/
theorem digit_height_closure (A : FiltrationCone F) (a : I → DigitProfile)
    (V : SampleSpace → I → 𝓞 F) :
    A.digitPoint a V ∈ closure {u : A | ∃ b, HeightLE u b} :=
  centered_height_closure _

/-- The same projection identity holds at every moving point.
This includes evaluation at the original marks. -/
theorem centered_hn_moving (ν : I ↪ OnePoint F) (z : I → A) [∀ i, IsCentered (z i)]
    (s : ℕ → OnePoint F) :
    boundedPart (movingFibre s (hnFiltration ν z)) = movingFibre s (hnFiltration ν z) := by
  rw [boundedPart_moving,fixed_hn ν (fun i => centered_fixed (z i))]

end JetGeometry
