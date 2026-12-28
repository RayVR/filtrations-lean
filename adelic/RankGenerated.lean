import ParabolicResponse

/-!
# The centered cone from the Gaussian generators and degrees

There is no path parameter in the construction. Start with a
partition profile, multiply by nonnegative scalars, and take
fibres of the response to a marked degree away from the marks.
The closure is the centered cone.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}


variable {I : Type} [Fintype I]

/-- The degree input at the marks. -/
def markedTable (ν : I ↪ OnePoint F) (z : I → X) (k : ℕ) (A : Subbundle X.M) : ℝ :=
  BundleFiltration.parabolicDegree ν (fun i => (k.factorial:ℝ≥0) • (z i).out k)
    (indicator A) / (k.factorial:ℝ)

/-- A finite construction with no height or Harder–Narasimhan operator. -/
inductive RankGenerated (X : FiltrationCone F) : X → Prop
  | seed (u : PartitionProfile) :
      RankGenerated X (ofConst (hyperfilter ℕ) (X.filtration u))
  | scale (c : ℝ≥0) {x : X} : RankGenerated X x → RankGenerated X (c • x)
  | fibre {J : Type} [Fintype J] {ν : J ↪ OnePoint F} {s : OnePoint F}
      {z : J → X} {p : LimitBundleFiltration X} :
      s ∉ Set.range ν → (∀ i, RankGenerated X (z i)) →
      RankResponse (Subbundle.finiteDegree X.M) (markedTable ν z) p →
      RankGenerated X (p.fibre s)

theorem RankGenerated.centered {x : X} (h : RankGenerated X x) : IsCentered x := by
  induction h with
  | seed u => exact (inferInstance : IsCentered (point X u))
  | scale c _ ih => exact ⟨isSubcone_centered.smul_mem c _ ih.mem⟩
  | @fibre J inst ν s z p off _ table ih =>
    have centered (i : J) : IsCentered (z i) := ih i
    rw [(centered_response ν z p).mpr table]
    exact isCentered_fibre_hnFiltration off

theorem generated_by_ranks {x : ℝ≥0 → X}
    (h : IsGeneratedPath (fun u => ofConst (hyperfilter ℕ) (X.filtration u) : _ → X) x)
    (t : ℝ≥0) : RankGenerated X (x t) := by
  induction h with
  | ray u => exact .scale t (.seed u)
  | smul b _ ih => exact .scale b ih
  | @fibre J inst ν s z off _ ih =>
    have centered (i : J) : IsCentered (z i t) := (ih i).centered
    exact .fibre (ν := ν) (z := fun i => z i t) off ih
      ((centered_response ν _ _).mp rfl)

theorem centered_from_ranks (X : FiltrationCone F) :
    closure {x : X | RankGenerated X x} = centered X := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ hx => (RankGenerated.centered hx).mem)
      isSubcone_centered.isClosed
  change centeredPoints (fun u => ofConst (hyperfilter ℕ) (X.filtration u) : _ → X) ⊆ _
  apply closure_mono
  rintro _ ⟨x,h,rfl⟩
  exact generated_by_ranks h 1

end HeightGeometry
