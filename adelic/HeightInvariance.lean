import HeightScaling

/-!
# The limiting height under a change of marked model

The two maps on the limit cones are inverse isometries.
An arbitrarily small relative error in either direction
is allowed on the degrees with one output coordinate.
The uniform additive error may depend on the relative error.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology Set FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
variable {g : B.M.Hom A.M}

theorem inverse_on_limit
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    (hg : PreservesMarks B.toAdelicModel A.toAdelicModel g) (x : A) :
    g.subspaceHom.mapUltralimit (f.subspaceHom.mapUltralimit x) = x := by
  have a := f.subspaceHom.represents_mapUltralimit x.represents_out
  exact (g.subspaceHom.represents_mapUltralimit a).unique x.represents_out
    (fun _ => RealFiltration.ext fun _ => marks_inverse hf hg _)

theorem dist_on_limit
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    (hg : PreservesMarks B.toAdelicModel A.toAdelicModel g) (x z : A) :
    dist (f.subspaceHom.mapUltralimit x) (f.subspaceHom.mapUltralimit z) = dist x z := by
  refine le_antisymm (f.subspaceHom.isNormPreservingContraction_mapUltralimit.dist_le x z) ?_
  have r := g.subspaceHom.isNormPreservingContraction_mapUltralimit.dist_le
    (f.subspaceHom.mapUltralimit x) (f.subspaceHom.mapUltralimit z)
  rwa [inverse_on_limit hf hg,inverse_on_limit hf hg] at r

theorem limit_le
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    (h : ∀ r : ℝ, 1 < r → ∃ d, UnitLower A B r d) (Λ : ℝ≥0) (x : A) :
    lipschitzHeight (A := B) Λ (f.subspaceHom.mapUltralimit x) ≤
      lipschitzHeight (A := A) Λ x := by
  have t : Tendsto (fun r : ℝ => r * lipschitzHeight (A := A) Λ x) (𝓝[>] 1)
      (𝓝 (1 * lipschitzHeight (A := A) Λ x)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).mul_const _
  rw [one_mul] at t
  refine le_of_tendsto_of_tendsto tendsto_const_nhds t ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨d,l⟩ := h r hr
  exact l.lipschitz hf (zero_lt_one.trans hr)
    (le_mul_of_one_le_left Λ.coe_nonneg (le_of_lt hr)) x

theorem limit_eq
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    (hg : PreservesMarks B.toAdelicModel A.toAdelicModel g)
    (h : ∀ r : ℝ, 1 < r → ∃ d, UnitLower A B r d)
    (k : ∀ r : ℝ, 1 < r → ∃ d, UnitLower B A r d) (Λ : ℝ≥0) (x : A) :
    lipschitzHeight (A := A) Λ x =
      lipschitzHeight (A := B) Λ (f.subspaceHom.mapUltralimit x) := by
  apply le_antisymm _ (limit_le hf h Λ x)
  have r := limit_le hg k Λ (f.subspaceHom.mapUltralimit x)
  rwa [inverse_on_limit hf hg] at r

end HeightGeometry.Tower
