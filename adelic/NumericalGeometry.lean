import FormulaDistance

/-!
# An equivalence test using only numbers indexed by finite systems

Graph differences at factorial denominators determine
the marked geometry and its local pairings. The sublevel
sets of the scalar degrees determine the limit height.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Multiplicity (represents_indicators)
open HeightGeometry.Rate
local notation "pt(" S ")" => (ofFamily U (fun k => RealFiltration.indicator (S k)))
local notation "mul₀(" j ")" => ((Nat.factorial j):ℝ)
local notation "fact" => (fun k : ℕ => (Nat.factorial k:ℝ≥0))
variable {q p : ℕ → ℝ≥0} {a : ℝ} {S : ℕ → A.M.Sub Unit}
local notation "Form" => (PPFormula (𝓞 F) Mark Unit)
local notation "run(" w "," X ")" =>
  (PPFormula.eval w (algebraMap (𝓞 F) F) (mark (FiltrationCone.toAdelicModel X)))

def FormulaCaps (A B : FiltrationCone F) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ w : Form,
    -unitValue A.toAdelicModel w.label w.eqn w.out / mul₀(k) ≤ b →
      ∃ z : Form, -unitValue B.toAdelicModel z.label z.eqn z.out / mul₀(k) ≤ b+ε ∧
        formulaDistance B z w ≤ ε

theorem formula_caps_iff (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f) :
    FormulaCaps A B ↔ CapInclusion A B f fact fact := by
  have eq (w : Form) : f.app run(w,A) = run(w,B) :=
    PreservesMarks.images hf w.label w.eqn w.out
  constructor
  · intro h b hb ε pos
    filter_upwards [h b hb ε pos] with k g X d l
    obtain ⟨w,r⟩ := as_image d
    have x : run(w,A) = X := r
    subst X
    obtain ⟨z,t,u⟩ := g w l
    rw [formula_distance,← eq w] at u
    exact ⟨_,formula_definable B z,t,u⟩
  intro h b hb ε pos
  filter_upwards [h b hb ε pos] with k g w l
  obtain ⟨Y,d,t,u⟩ := g _ (formula_definable A w) l
  obtain ⟨z,r⟩ := as_image d
  have y : run(z,B) = Y := r
  subst Y
  exact ⟨z,t,by rwa [formula_distance,← eq w]⟩

theorem numerical_geometry :
    SameAsymptotes A.toAdelicModel B.toAdelicModel ∧ FormulaCaps A B ∧ FormulaCaps B A ↔
      ∃! f : A.M.Hom B.M, PreservesMarks A.toAdelicModel B.toAdelicModel f ∧
        SamePairings A.toAdelicModel B.toAdelicModel f ∧
        ∀ (x : A) (b : ℝ), HeightLE (X := A) x b ↔
          HeightLE (X := B) (f.subspaceHom.mapUltralimit x) b := by
  constructor
  · rintro ⟨h,u,v⟩
    obtain ⟨m,n,⟨hm,l⟩,⟨hn,_⟩,_⟩ := EqualCosts.isomorphism (SameAsymptotes.costs h)
    exact ⟨m,⟨hm,l,(caps_iff_same_height hm hn).mp
      ⟨(formula_caps_iff hm).mp u,(formula_caps_iff hn).mp v⟩⟩,fun _ k => marks_unique k.1 hm⟩
  rintro ⟨m,⟨hm,l,h⟩,_⟩
  have z : SameAsymptotes A.toAdelicModel B.toAdelicModel :=
    SameGraphDrops.asymptotes (SamePairings.graphs l hm)
  obtain ⟨_,n,_,⟨hn,_⟩,_⟩ := EqualCosts.isomorphism (SameAsymptotes.costs z)
  obtain ⟨u,v⟩ := (caps_iff_same_height hm hn).mpr h
  exact ⟨z,(formula_caps_iff hm).mpr u,(formula_caps_iff hn).mpr v⟩

end HeightGeometry.Tower
