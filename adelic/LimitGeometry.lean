import HeightInvariance
import HeightMinimum

/-!
# The arithmetic height relation from one-coordinate degrees

The constant in a uniform comparison is independent
of the number of variables and equations.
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

theorem UnitLower.relative (h : UnitLower A B 1 C) (r : ℝ) (hr : 1 < r) :
    ∃ d, UnitLower A B r d := by
  obtain ⟨L,b⟩ := A.bddAbove_boxDeg (ι := Unit) (l := 0)
  refine ⟨C + (r-1)*L,?_⟩
  intro H J _ _ s q p
  have le : unitValue A.toAdelicModel s q p ≤ L := b (mem_range_self _)
  linarith only [h s q p,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hr.le)]

theorem near_height_iff
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    {g : B.M.Hom A.M} (hg : PreservesMarks B.toAdelicModel A.toAdelicModel g)
    (h : ∀ r : ℝ, 1 < r → ∃ d, UnitLower A B r d)
    (k : ∀ r : ℝ, 1 < r → ∃ d, UnitLower B A r d) (x : A) (a b : ℝ) :
    NearHeightLE (X := A) a x b ↔ NearHeightLE (X := B) a (f.subspaceHom.mapUltralimit x) b := by
  unfold NearHeightLE
  exact forall_congr' fun Λ => by rw [limit_eq hf hg h k]

theorem transport_limit (h : SameGraphDrops A.toAdelicModel B.toAdelicModel)
    (u : ∀ r : ℝ, 1 < r → ∃ d, UnitLower A B r d)
    (v : ∀ r : ℝ, 1 < r → ∃ d, UnitLower B A r d) :
    ∃! f : A.M.Hom B.M, PreservesMarks A.toAdelicModel B.toAdelicModel f ∧
      SamePairings A.toAdelicModel B.toAdelicModel f ∧
      (∀ x z : A, dist (f.subspaceHom.mapUltralimit x) (f.subspaceHom.mapUltralimit z) =
        dist x z) ∧
      (∀ Λ (x : A), lipschitzHeight (A := A) Λ x =
        lipschitzHeight (A := B) Λ (f.subspaceHom.mapUltralimit x)) ∧
      ∀ (x : A) b, HeightLE (X := A) x b ↔ HeightLE (X := B) (f.subspaceHom.mapUltralimit x) b := by
  obtain ⟨m,n,⟨hm,p⟩,⟨hn,_⟩,_⟩ :=
    EqualCosts.isomorphism (SameAsymptotes.costs (SameGraphDrops.asymptotes h))
  exact ⟨m,⟨hm,p,dist_on_limit hm hn,limit_eq hm hn u v,
    fun x b => near_height_iff hm hn u v x 0 b⟩,fun _ k => marks_unique k.1 hm⟩

theorem SameUnitValues.bound (h : SameUnitValues A.toAdelicModel B.toAdelicModel) :
    UnitLower A B 1 0 := by
  intro H J _ _ s q p
  rw [one_mul,add_zero,h]

end HeightGeometry.Tower
