import GaussianJoins

/-!
# A row of any nonzero length

A duplicate column leaves the rank unchanged at every scale.
Thus the expected maximum also gives the unbordered volume.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter NumberField IsDedekindDomain Discrete
  Discrete.PartitionProfile ValuedModule Tensor Gaussian Gaussian.GaussianRank
  Gaussian.RankFamily Real Topology MetricLattice ValuedLattice Matrix
open scoped NNReal House

namespace HeightGeometry.SiteLaw
open Lines Joins

variable {I : Type} [Fintype I] [Nonempty I]
  {K O : Type} [Field K] [CommRing O] (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "Samples" => (Site → ℝ)

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
  (N : RankFamily K → GaussianRank O)
  (rot : ∀ c i, N (RankFamily.rotate c i) = (N i).rotate c)
local notation "W" => meanDilationSlope N lim sym rot

omit [Nonempty I] in
theorem duplicate (M : GaussianRank O) (r : ℝ≥0) (A : I → Label) (i : I) :
    (M.dilationSlope r).vol (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))).bordered
      (Sum.elim A (fun _ => A i)) =
    (M.dilationSlope r).vol (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))) A := by
  have b : (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))).bordered =
      Matrix.of (fun (_ : Unit) (_ : I ⊕ Unit) => (1:O)) := by
    ext j k
    cases k <;> simp [Matrix.bordered]
  let B := Sum.elim A (fun _ : Unit => A i)
  have eq : M.rankAllOnes (0 : Unit → Label) (r • B) =
      M.rankAllOnes (0 : Unit → Label) (r • A) := by
    apply le_antisymm
    · apply M.rankAllOnes_mono (fun j => ⟨j,le_rfl⟩)
      rintro (k|_)
      · exact ⟨k,le_rfl⟩
      exact ⟨i,le_rfl⟩
    exact M.rankAllOnes_mono (fun j => ⟨j,le_rfl⟩) (fun k => ⟨Sum.inl k,le_rfl⟩)
  rw [b]
  unfold rankAllOnes at eq
  simp only [dilationSlope]
  rw [eq]

theorem row_expect (A : I → V) :
    (W).vol (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))) (frame g ∘ A) =
      ∫ ω, supAll (fun i => score ω (A i)) ∂law := by
  let i := Classical.choice ‹Nonempty I›
  have eq := join_row (W) g A i
  rw [join_expect] at eq
  have fr : frames (fun _ => g) (Sum.elim A (fun _ : Unit => A i)) =
      Sum.elim (frame g ∘ A) (fun _ => (frame g ∘ A) i) :=
    funext fun j => by cases j <;> rfl
  rw [fr] at eq
  refine Eq.trans ?_ eq.symm
  exact congrArg μ (funext fun q => (duplicate (N q) q.scale (frame g ∘ A) i).symm)

end HeightGeometry.SiteLaw
