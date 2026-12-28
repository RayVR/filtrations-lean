import HeightComparison

/-!
# Uniform errors vanish at the factorial limit

A filtration with O(k!) levels incurs O(k!) additive error.
The public height divides by (k!)². The same comparison
holds for the infimum over all approximations.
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

theorem UnitLower.witness (h : UnitLower A B ρ C)
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f) (pos : 0 ≤ ρ)
    (mem : (ξ,c) ∈ A.heightWitnesses) (lt : ρ * c < c') :
    (f.subspaceHom.mapUltralimit ξ,c') ∈ B.heightWitnesses := by
  obtain ⟨L,y,a,b⟩ := mem
  refine ⟨L,fun k => (y k).map f.subspaceHom,map_approximation hf a,?_⟩
  let D := 2 * C + B.boxDeg 0 (⊤ : B.M.Sub Unit) - ρ * A.boxDeg 0 (⊤ : A.M.Sub Unit)
  have small : ∀ᶠ k : ℕ in U, L * D / k.factorial ≤ c' - ρ * c :=
    (tendsto_factorial_hyperfilter.const_div_atTop _).eventually_le_const (sub_pos.2 lt)
  filter_upwards [b,small] with k l s
  have r := h.height hf (a.hasIntegerJumps k) (a.stepsIn k)
  change B.height ((y k).map f.subspaceHom) ≤
    ρ * A.height (y k) + (↑(k.factorial * L) : ℝ) * D at r
  rw [Nat.cast_mul] at r
  refine (div_le_div_of_nonneg_right r (sq_nonneg _)).trans ?_
  rw [add_div,mul_div_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_left l pos) le_rfl).trans ?_
  rw [← le_sub_iff_add_le']
  refine le_trans ?_ s
  simp [field]

theorem UnitLower.lipschitz (h : UnitLower A B ρ C)
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f) (pos : 0 < ρ)
    {Γ : ℝ≥0} (le : (Γ:ℝ) ≤ ρ * Λ) (x : A) :
    lipschitzHeight (A := B) Γ (f.subspaceHom.mapUltralimit x) ≤
      ρ * lipschitzHeight (A := A) Λ x := by
  rw [← div_le_iff₀' pos]
  unfold lipschitzHeight
  apply le_ciInf
  rintro ⟨⟨z,a⟩,m⟩
  rw [div_le_iff₀' pos]
  apply le_of_forall_pos_le_add
  intro ε e
  have u := lipschitzHeight_le (A := B) (Λ := Γ)
    (x := f.subspaceHom.mapUltralimit x) (T := 0)
    (h.witness hf pos.le m (c' := ρ * a + ε) (lt_add_of_pos_right _ e))
  have l := mul_le_mul_of_nonneg_left
    (f.subspaceHom.isNormPreservingContraction_mapUltralimit.dist_le z x) Γ.coe_nonneg
  change lipschitzHeight (A := B) Γ (f.subspaceHom.mapUltralimit x) ≤
    ρ * (a - (0:ℝ) + Λ * dist z x) + ε
  simp only [Pi.zero_apply,sub_zero] at u
  linarith only [u,l,mul_le_mul_of_nonneg_right le (dist_nonneg (x := z) (y := x))]

end HeightGeometry.Tower
