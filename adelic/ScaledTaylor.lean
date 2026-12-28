import PolynomialCurve
import ScaledSections

/-!
# Taylor curves commute with a change of scale

Replace a tuple F of binary forms by F(X,cY). The expansion
at cs of the new tuple is the expansion at s of the old one
with each coefficient multiplied by a power of c. The local
conditions pass to the new tuple. Pull back its filtration
by T ↦ cT and use uniqueness for the old tuple.
-/

noncomputable section
open NumberField ModP SpectralMeasure DigitProfile FiltrationCone ParabolicBundle
open LimitBundleFiltration CatZeroCone Discrete Matrix
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ}
  {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W Z : SampleSpace → κ → 𝓞 F} {a : κ → DigitProfile} {θ : DigitProfile}
  {c : 𝓞 F} {Ω Ψ : LimitBundleFiltration A}

local notation "T" V:max => (fun q y b => IsLocalDegreeCondition (A := A) P a V q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "move" => OnePoint.map ((c : 𝓞 F) * ·)

omit [NumberField F] in
/-- A change of scale on the binary form gives a diagonal change
of its Taylor coefficients in the corresponding chart. -/
private theorem scale_chart (eq : ∀ x i, Z x i = W x i * c ^ P.order (P.rev i))
    (s : OnePoint (𝓞 F)) :
    ∃ f : κ → 𝓞 F, ∀ x i, P.chart (move s) (Z x) i = P.chart s (W x) i * f i := by
  classical
  cases s with
  | infty =>
    exact ⟨fun i => c ^ P.order i,fun x i => by simp [eq]⟩
  | coe u =>
    let d : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![1,0;0,c]
    have matrices : d * (frame (.some (c*u))).1 = (frame (.some u)).1 * d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d,val_frame,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
    have diag (x) : Z x = W x ᵥ* P.formAction d := by
      funext i
      simp [d,P.formAction_diagonal,Matrix.vecMul_diagonal,eq]
    refine ⟨fun i => c ^ P.order (P.rev i),fun x i => ?_⟩
    have swap : P.chart (.some (c*u)) (Z x) = P.chart u (W x) ᵥ* P.formAction d := by
      simp only [diag,P.chart_apply,vecMul_vecMul,← map_mul,matrices]
    change P.chart (.some (c*u)) (Z x) i = _
    rw [swap]
    simp [d,P.formAction_diagonal,Matrix.vecMul_diagonal]

private theorem scale_test (eq : ∀ x i, Z x i = W x i * c ^ P.order (P.rev i))
    {s y b} (test : (T W) s y b) : (T Z) (move s) y b := by
  obtain ⟨C,ξ,supp,absorbs,ok⟩ := test
  obtain ⟨f,hf⟩ := scale_chart eq s
  let D := LinearMap.mulRight (𝓞 F) f
  have same : P.chart (move s) ∘ Z = D ∘ (P.chart s ∘ W) :=
    funext fun x => funext (hf x)
  refine ⟨C,ξ,supp,?_,ok⟩
  rw [same]
  refine absorbs.comp D ?_
  intro i j nz
  by_cases e : i = j
  · exact e ▸ le_rfl
  exact False.elim (nz (by simp [D,e]))

/-- Pulling the filtration back preserves the joint lower bound
at distinct marked points. -/
theorem scale_conditions (nz : algebraMap (𝓞 F) F c ≠ 0)
    (eq : ∀ x i, Z x i = W x i * c ^ P.order (P.rev i))
    (h : Ψ.MeetsConditions (T Z) Δ) :
    (Ψ.pullback (scaleLine _ nz)).MeetsConditions (T W) Δ := by
  let φ := scaleLine _ nz
  have cinj : Function.Injective ((c : 𝓞 F) * ·) :=
    mul_right_injective₀ (RingOfIntegers.coe_ne_zero_iff.mp nz)
  have degree : (Ψ.pullback φ).degree ≤ Ψ.degree := by
    simpa [φ] using (h.finite.degreeLE.pullback φ).degree_le
  refine ⟨h.finite.pullback φ,?_⟩
  intro I _ s y b tests inj
  have apart : Function.Injective (move ∘ s) := (Option.map_injective cinj).comp inj
  have lower := h.sum_sub_le (fun i => scale_test eq (tests i)) apart
  refine lower.trans (sub_le_sub (Finset.sum_le_sum fun i _ => ?_) degree)
  have value : φ ((s i).map (algebraMap _ F)) = (move (s i)).map (algebraMap _ F) := by
    cases s i <;> simp [φ]
  have small := mul_localParabolicDegree_le_pullback _ (y i) Ψ (c := 1)
    (by simpa only [Nat.cast_one] using RationalMap.apply_eq_iff_one_le_multiplicity.mp value :
      (1 : ℕ) ≤ φ.multiplicity ((s i).map (algebraMap _ F)) ((move (s i)).map (algebraMap _ F)))
  simp only [Nat.cast_one,one_mul,one_smul] at small
  exact small

/-- The equality is between whole limit bundle filtrations. -/
theorem scale_taylor (nz : algebraMap (𝓞 F) F c ≠ 0)
    (eq : ∀ o i, Z o i = W o i * c ^ P.order (P.rev i))
    (full : A.HasFullNorm (fun _ => θ) W) (support : ∀ k, (a k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a)
    (left : Ω.MeetsConditions (T W) Δ) (right : Ψ.MeetsConditions (T Z) Δ)
    (short : ‖Ω‖ ≤ profileNorm a) (short' : ‖Ψ‖ ≤ profileNorm a) :
    Ψ.pullback (scaleLine _ nz) = Ω := by
  let s : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have many (i) : A.HasFullNorm a (P.chart (s i) ∘ W) :=
    (full.chart_comp _).of_isSupportedIn support
  exact (unique_curve (s := s) many chain).unique
    ⟨scale_conditions nz eq right,(norm_pullback ..).trans_le short'⟩ ⟨left,short⟩

end JetGeometry
