import SweepGeometry
import ConcaveIndex

/-!
# Opposite scores cover the residue space

The local axiom only assumes one level and one frame.
Equivariance permits a separate permutation in each column.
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

theorem residue_pair (ξ : Site →₀ ℝ) (b : ℝ) :
    (r(1)).app ((A.filtration (ofCoeffs ξ)).step b) ⊔
      (r(1)).app ((A.filtration (ofCoeffs (-ξ))).step (-b)) = ⊤ := by
  have e := (A.lattice_step_mem_uIcc v ξ (-ξ) b (-b)).2
  simp only [add_neg_cancel,ofCoeffs_zero,A.filtration_zero,step_zero,le_refl,ite_true] at e
  rw [eq_top_iff,← (r(1)).app_top]
  have bound {X Y Z : (adicQuotient (𝓞 F) P 1).Sub Unit} (l : X.1 ≤ Y.1 ⊔ Z.1) :
      X ≤ Y ⊔ Z := by
    rw [← join_value] at l
    exact Subquotient.coe_le_coe.mp l
  exact bound e

theorem permuted_residue (g₀ : LocalPerm) (ξ : Site →₀ ℝ) (b : ℝ) :
    (r(1)).app ((A.filtration (g₀ • ofCoeffs ξ)).step b) ⊔
      (r(1)).app ((A.filtration (g₀ • ofCoeffs (-ξ))).step (-b)) = ⊤ := by
  let e := Symmetry.ofLocalPerm g₀
  have step (u : Site →₀ ℝ) (a : ℝ) :
      (A.filtration (g₀ • ofCoeffs u)).step a =
        (A.action e).app ((A.filtration (ofCoeffs u)).step a) :=
    congrArg (fun x : A.M.Filtration => x.step a) (A.filtration_smul e (ofCoeffs u))
  let Q := adicQuotient (𝓞 F) P 1
  let f : Q.Hom Q := (P).quotientAction (n := 1) (algebraMap (𝓞 F) _)
    ((A.lattices v).placeAction e)
  have h (S : A.M.Sub Unit) : (r(1)).app ((A.action e).app S) = f.app ((r(1)).app S) :=
    (L).isEquivariant_reductionAlong (σ := .id (𝓞 F))
      (ℓ := algebraMap (𝓞 F) _) 1 rfl ((A.lattices v).isEquivariant e) S
  rw [step,step,h,h,← f.app_sup,residue_pair,Reduction.app_top]

theorem residue_onto (onto : Function.Surjective p.mulVec) (t : ℝ) :
    (((r(1)).app X(t)).map p) ⊔ (((r(1)).app Y(t)).map p) = ⊤ := by
  let S (u : J → Vec) (a : ℝ) (j : J) :=
    (r(1)).app ((A.filtration (g j • ofCoeffs (u j).1)).step (a-(u j).2))
  have m (u : J → Vec) (a : ℝ) : (r(1)).app hit(A,frames g u,a) = Sub.box (S u a) :=
    (r(1)).isLax.map_box _
  have cover (j : J) : S z t j ⊔ S (-z) (-t) j = ⊤ := by
    change (r(1)).app ((A.filtration (g j • ofCoeffs (z j).1)).step (t-(z j).2)) ⊔
      (r(1)).app ((A.filtration (g j • ofCoeffs (-(z j).1))).step (-t- -(z j).2)) = ⊤
    rw [show -t - -(z j).2 = -(t-(z j).2) by ring,permuted_residue]
  rw [m,m]
  have k := (Windows.generates_map p (S z t)).sup (Windows.generates_map p (S (-z) (-t)))
  have u := Windows.generates_map p (M := adicQuotient (𝓞 F) P 1) fun _ => ⊤
  classical
  obtain ⟨w,rw'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  rw [show Sub.box (M := (adicQuotient (𝓞 F) P 1).toValuedModule) (fun _ : J => ⊤) = ⊤
    from Sub.top_pow,Sub.map_top_of_mul_eq_one rw'] at u
  exact k.unique ((funext cover).symm ▸ u)

end HeightGeometry.Tower
