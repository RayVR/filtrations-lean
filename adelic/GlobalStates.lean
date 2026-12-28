import WholeStates

/-!
# The expectation at a single threshold
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable (s : J → Label) {t : ℝ}
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (in₀(A,s)) t)
local notation "full" => (Real.log d * Fintype.card I)
variable {n : ℕ} [NeZero n]
local notation "X(" t ")" => hit(A,frames g z,t)
local notation "Y(" t ")" => hit(A,frames g (-z),(-t))
variable (onto : Function.Surjective p.mulVec) (τ : ℝ)
local notation "gen(" t ")" => (dim (Sub.map K(p) X(t) ⊓ Sub.map K(p) Y(t)))
local notation "score(" d "," t ")" => (cutValue A p p d X(t) Y(t))
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))
local notation "red(" n "," p ")" => (Matrix.map p mod₀(n))
open ProbabilityTheory
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "V(" u ")" => (NNReal.mk (siteVariance u) siteVariance_nonneg)
variable (g₀ : LocalPerm)
local notation "common" => (fun _ : J => g₀)
local notation "at(" z "," t ")" => hit(A,frames common z,t)
local notation "left(" z "," ω "," t ")" => (Set.ofPred (fun j => t ≤ SiteLaw.score ω (z j)))
local notation "right(" z "," ω "," t ")" => (Set.ofPred (fun j => SiteLaw.score ω (z j) ≤ t))
local notation "principal" => (Ideal.span ({δ} : Set (𝓞 F)))
local notation "Alph" => (𝓞 F ⧸ principal)
local notation "modD" => (Ideal.Quotient.mk principal)
local notation "factors" => (Finsupp.support (divisor δ))
local notation "ex(" w ")" => (orderAt d w)
local notation "prime(" w ")" => (HeightOneSpectrum.asIdeal w ^ ex(w))
local notation "degF" => ((Module.finrank ℚ F) : ℝ)

theorem expected_states (t : ℝ) (onto : Function.Surjective p.mulVec)
    {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (lawν : FrameLaw A ν) :
    Integrable (fun ω => stateCost p d z ω t) ν ∧
      (∫ ω, stateCost p d z ω t ∂ν) =
        degF * cutValue A p p d at(z,t) at((-z),(-t)) := by
  have h (w) (hw : w ∈ factors) :
      Integrable (fun ω => cutCount w p ex(w) z ω t) ν ∧
      (∫ ω, cutCount w p ex(w) z ω t ∂ν) =
        degF * (w.normalizedLogNorm * commonLength A w p p d at(z,t) at((-z),(-t))) := by
    have e : ex(w) ≠ 0 := by
      intro a
      exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,a,Nat.cast_zero])
    let : NeZero ex(w) := ⟨e⟩
    obtain ⟨i,k⟩ := local_states A w p z g₀ t onto lawν (n := ex(w))
    refine ⟨i,?_⟩
    rw [k,commonLength,dite_eq_right e,HeightOneSpectrum.normalizedLogNorm]
    have ne : degF ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
    field_simp
  simp only [cost_split]
  refine ⟨integrable_finsetSum _ (fun w hw => (h w hw).1),?_⟩
  rw [integral_finsetSum _ (fun w hw => (h w hw).1),cutValue,Finset.mul_sum]
  exact Finset.sum_congr rfl fun w hw => (h w hw).2

omit [NumberField F] [Fintype I] in
theorem measurable_states : Measurable (fun u : ℝ × (Site → ℝ) => stateCost p d z u.2 u.1) := by
  classical
  let s := fun u : ℝ × (Site → ℝ) => fun j => if u.1 ≤ SiteLaw.score u.2 (z j) then true else false
  let t := fun u : ℝ × (Site → ℝ) => fun j => if SiteLaw.score u.2 (z j) ≤ u.1 then true else false
  have m (j) : Measurable (fun u : ℝ × (Site → ℝ) => SiteLaw.score u.2 (z j)) :=
    (SiteLaw.measurable_score (z j)).comp measurable_snd
  have ms : Measurable s := Measurable.of_eval fun j =>
    Measurable.ite (measurableSet_le measurable_fst (m j)) measurable_const measurable_const
  have mt : Measurable t := Measurable.of_eval fun j =>
    Measurable.ite (measurableSet_le (m j) measurable_fst) measurable_const measurable_const
  let f (b : (J → Bool) × (J → Bool)) :=
    stateLog p d {j | b.1 j = true} {j | b.2 j = true}
  have e : (fun u : ℝ × (Site → ℝ) => stateCost p d z u.2 u.1) =
      (fun u => f (s u,t u)) := by ext u; simp [stateCost,f,s,t]
  rw [e]
  exact (measurable_of_finite f).comp (ms.prodMk mt)

end HeightGeometry.Tower
