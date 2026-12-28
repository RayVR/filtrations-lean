import GaussianImage

/-!
# An exact count for one side of a cut

A common change of frame acts by an isometry on
each quotient. This gives a finite count at every
depth for any probability law that represents the frame.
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

theorem same_frame (t : ℝ) :
    dim (((r(n)).app at(z,t)).map p) =
    dim (((r(n)).app (Sub.box fun j => st((z j).1,t-(z j).2))).map p) := by
  let e := Symmetry.ofLocalPerm g₀
  let S (j : J) := st((z j).1,t-(z j).2)
  have step (j : J) :
      (A.filtration (g₀ • ofCoeffs (z j).1)).step (t-(z j).2) =
        (A.action e).app (S j) :=
    congrArg (fun x : A.M.Filtration => x.step (t-(z j).2)) (A.filtration_smul e (ofCoeffs (z j).1))
  have eq : at(z,t) = (A.action e).app (Sub.box S) := by
    rw [(A.action e).isLax.map_box,← funext step]
    rfl
  let Q := adicQuotient (𝓞 F) P n
  let f : Q.Hom Q := (P).quotientAction (n := n) (algebraMap (𝓞 F) _)
    ((A.lattices v).placeAction e)
  have h : (r(n)).app ((A.action e).app (Sub.box S)) = f.app ((r(n)).app (Sub.box S)) :=
    (L).isEquivariant_reductionAlong (σ := .id (𝓞 F))
      (ℓ := algebraMap (𝓞 F) _) n rfl ((A.lattices v).isEquivariant e) (Sub.box S)
  rw [eq,h,← f.app_map,f.dim_app]

def sideCount (n : ℕ) (z : J → Vec) (ω : Site → ℝ) (t : ℝ) :=
  logImage v (restrictColumns p left(z,ω,t)) n

theorem one_side (t : ℝ)
    {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (lawν : FrameLaw A ν) :
    Integrable (fun ω => sideCount v p n z ω t) ν ∧
      (∫ ω, sideCount v p n z ω t ∂ν) =
        (n:ℝ) * v.logNorm * dim (((r(n)).app at(z,t)).map p) := by
  let ξ := fun j => (z j).1
  let a := fun j => t-(z j).2
  have e : (fun ω => sideCount v p n z ω t) =
      fun ω => logAt v p n a (fun j => (Finsupp.linearCombination ℝ ω) (ξ j)) := by
    ext ω
    apply congrArg (fun s => logImage v (restrictColumns p s) n)
    ext j
    change t ≤ (Finsupp.linearCombination ℝ ω) (ξ j) + (z j).2 ↔ _
    exact sub_le_iff_le_add.symm
  rw [e,same_frame]
  exact frame_count A v p ξ a lawν

end HeightGeometry.Tower
