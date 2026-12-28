import SeparateEvents
import ClosedEvents

/-!
# Complements of threshold events at every depth

Take the closed threshold in the forward direction.
The complementary event is a limit of opposite steps.
That same complement works at every finite place and
depth, including when the threshold has positive mass.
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
variable {n : ℕ} [NeZero n] (S : A.M.Sub Unit) (p : Matrix I J (𝓞 F))
local notation "Q₀" => (adicQuotient (𝓞 F) P n)
local notation "R₀" => (reduction L n)
local notation "V₀" => (Reduction.app R₀ S)
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))
local notation "red(" n "," p ")" => (Matrix.map p mod₀(n))
open Gaussian Discrete Discrete.PartitionProfile
variable {D : Sublattice (A.M.Sub Unit)}
  (closed : IsClosed (D : Set (A.M.Sub Unit)))
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "step₀(" u "," t ")" => (Reduction.app R₀ st(u,t))

theorem opposite_event (ξ : Site →₀ ℝ) (t : ℝ) :
    step₀(ξ,t) ⊔ step₀((-ξ),(-t)) = ⊤ := by
  let o := (1 : Matrix Unit Unit (𝓞 F))
  have h : ((r(1)).app ((st(ξ,t)).directSum st((-ξ),(-t)))).map (o.fromCols o) = ⊤ := by
    rw [reduced_sum,Sub.map_one,Sub.map_one,residue_pair]
  have e := onto_higher L _ _ (m := n) h
  rwa [reduced_sum,Sub.map_one,Sub.map_one] at e

omit [NeZero n] in
theorem strict_disjoint (ξ : Site →₀ ℝ) {t b : ℝ} (lt : b < t) :
    st(ξ,t) ⊓ st((-ξ),(-b)) = ⊥ := by
  have h := step_inf_step_le_step_coneAdd (A.filtration (ofCoeffs ξ))
    (A.filtration (ofCoeffs (-ξ))) t (-b)
  rw [← A.filtration_ofCoeffs_add,add_neg_cancel,ofCoeffs_zero,A.filtration_zero,
    RealFiltration.step_zero,ite_eq_right (not_le.mpr (by linarith : 0 < t + -b))] at h
  exact le_bot_iff.mp h

include closed in
omit [NeZero n] in
theorem strict_event (ξ : Site →₀ ℝ) (t : ℝ)
    (inside : (A.filtration (ofCoeffs (-ξ))).StepsIn D) :
    ∃ Y ∈ D, st(ξ,t) ⊓ Y = ⊥ ∧ st(ξ,t) ⊔ Y = ⊤ ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (m : ℕ) [NeZero m],
        ((A.lattices w).reduction m).app st(ξ,t) ⊓
          ((A.lattices w).reduction m).app Y = ⊥ := by
  obtain ⟨u,mono,lt,lim⟩ := exists_seq_strictMono_tendsto_nhdsWithin t
  let Y (k : ℕ) := st((-ξ),(-u k))
  have inc : Monotone Y := fun a b le =>
    (A.filtration (ofCoeffs (-ξ))).antitone_step (neg_le_neg (mono.monotone le))
  obtain ⟨Z,hZ⟩ := MetricLattice.exists_tendsto_of_monotone inc
    (fun k => val_mono (show Y k ≤ ⊤ from le_top))
  have d : st(ξ,t) ⊓ Z = ⊥ := by
    have c : IsClosed {T : A.M.Sub Unit | st(ξ,t) ⊓ T = ⊥} :=
      isClosed_eq (by fun_prop) continuous_const
    exact c.mem_of_tendsto hZ (Eventually.of_forall fun k => strict_disjoint A ξ (lt k))
  have both (w : HeightOneSpectrum (𝓞 F)) (m : ℕ) [NeZero m] :
      st(ξ,t) ⊔ Z = ⊤ ∧ ((A.lattices w).reduction m).app st(ξ,t) ⊓
        ((A.lattices w).reduction m).app Z = ⊥ := by
    let R := (A.lattices w).reduction m
    apply reduction_complements R d
    have h : IsClosed {T : A.M.Sub Unit × A.M.Sub Unit | R.app T.1 ⊔ R.app T.2 = ⊤} :=
      isClosed_eq (by fun_prop) continuous_const
    have l := ((A.filtration (ofCoeffs ξ)).continuousWithinAt_step t).tendsto.comp lim
    exact h.mem_of_tendsto (l.prodMk_nhds hZ)
      (Eventually.of_forall fun k => opposite_event A w (n := m) ξ (u k))
  obtain ⟨w⟩ := (inferInstance : Nonempty (HeightOneSpectrum (𝓞 F)))
  exact ⟨Z,closed.mem_of_tendsto hZ (Eventually.of_forall (fun k => inside _)),
    d,(both w 1).1,fun r m _ => (both r m).2⟩

end HeightGeometry.Tower
