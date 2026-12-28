import LocalStates

/-!
# The product decomposition of a principal quotient

Use the support and exponents that occur in the
global pairing.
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

theorem principal_ne : principal ≠ 0 := by
  rw [Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr d.pos.ne'

theorem maximal_power :
    v.maxPowDividing principal = prime(v) := by
  unfold HeightOneSpectrum.maxPowDividing
  congr 1
  have h := coe_divisor (u := δ) (𝔭 := v)
  rw [order_eq,NNReal.coe_natCast] at h
  change (ex(v) : ℝ) = (v.ord (algebraMap (𝓞 F) F δ) : ℝ) at h
  rw [v.ord_eq_count,← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coeIdeal F v (principal_ne d),Int.cast_natCast] at h
  exact_mod_cast h.symm

theorem principal_product :
    (∏ x : ↥factors, prime(x.val)) = principal := by
  have h := Ideal.finprod_heightOneSpectrum_factorization (principal_ne (F := F) d)
  simp only [maximal_power] at h
  have subset : Function.mulSupport (fun w : HeightOneSpectrum (𝓞 F) => prime(w)) ⊆ ↑factors := by
    intro w hw
    apply Finsupp.mem_support_iff.mpr
    intro z
    change prime(w) ≠ 1 at hw
    apply hw
    simp [orderAt,z]
  rw [finprod_eq_prod_of_mulSupport_subset _ subset,← Finset.prod_attach] at h
  exact h

theorem prime_split :
    ∃ e : Alph ≃+* (∀ x : ↥factors, 𝓞 F ⧸ prime(x.val)),
      ∀ (a : 𝓞 F) (x : ↥factors),
        e ((modD) a) x = Ideal.Quotient.mk prime(x.val) a := by
  refine ⟨HeightOneSpectrum.quotientEquivPiOfProdEq principal
    (fun x : ↥factors => x.val) (fun x => ex(x.val))
    (fun _ _ h e => h (Subtype.ext e)) (principal_product d),?_⟩
  intro a x
  unfold HeightOneSpectrum.quotientEquivPiOfProdEq
  rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk]
  rfl

end HeightGeometry.Tower
