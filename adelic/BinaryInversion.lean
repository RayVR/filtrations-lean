import TwoShifts

/-!
# Recover a local image table at one fixed modulus

Use the given matrix and two copies of the identity, with no
change of modulus. The two reference positions are zero and one.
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
local notation "full" => (Real.log d * Fintype.card I)
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
variable (B : AdelicModel F) (m : J → Mark)

local notation "τ(" t "," x "," y ")" =>
  (ite (0 < (t:ℝ)) (x*t) (y*t))
local notation "columns(" A "," m "," x "," y ")" =>
  (fun j => mark A (Prod.fst (m j),τ((Prod.snd (m j)),x,y)))
local notation "R(" A "," m "," x "," y ")" =>
  (modularRank A p d (Sub.box columns(A,m,x,y)))

variable (a b : ℝ)
local notation "S(" A "," m ")" => (signedLoss A p d m)
local notation "x₀(" a "," t ")" => (a*t)
local notation "y₀(" b "," t ")" => (b*(1-t))

local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
local notation "loss(" A "," s ")" =>
  (∫ t in (0:ℝ)..1, full - modularRank A p d hit(A,s,t))
local notation "pair₀" => ((J ⊕ I) ⊕ I)
variable [DecidableEq I]
local notation "ref₀" => (Matrix.fromCols (Matrix.fromCols p 1) 1)
local notation "q₀(" A "," g "," z ")" => (arithmeticSweep A ref₀ d g z)
variable (same : ∀ (g : (J ⊕ I) ⊕ I → LocalPerm) (z : (J ⊕ I) ⊕ I → (Site →₀ ℝ) × ℝ),
  (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) →
  arithmeticSweep A ((p.fromCols 1).fromCols 1) d g z =
    arithmeticSweep B ((p.fromCols 1).fromCols 1) d g z)

include same in
theorem binary_areas (s : J → Label) (l : ∀ j, (s j).2 = 0 ∨ (s j).2 = 1) :
    loss(A,s) = loss(B,s) := by
  obtain ⟨g,z,rfl⟩ := exists_frames s
  let r (U : AdelicModel F) (b : ℝ) :=
    modularArea U p p d in₀(U,frames g z) in₀(U,frames g (-z)) 0 b
  have eq (b : ℝ) (k : b = 0 ∨ b = 1) : r A b = r B b := by
    have le : 0 ≤ b := k.elim (fun e => e.ge) (fun e => e.symm ▸ zero_le_one)
    obtain ⟨g',z',w,u⟩ := opposite_reference p g z le
    have h : ∀ j, (z' j).2 = 0 ∨ (z' j).2 = 1 := by
      intro j
      rcases w j with e|e|⟨i,e⟩
      · exact .inl e
      · rw [e]; exact k
      rw [e]
      exact l i
    exact (u A d).symm.trans ((same g' z' h).trans (u B d))
  have e := congrArg₂ (· - ·) (eq 1 (.inr rfl)) (eq 0 (.inl rfl))
  unfold r at e
  rwa [area_difference A _ _ _ _ _ zero_le_one,
    area_difference B _ _ _ _ _ zero_le_one] at e

include same in
theorem binary_at_nonzero (nz : ∀ j, (m j).2 ≠ 0) :
    modularRank A p d (markedBox A m) = modularRank B p d (markedBox B m) := by
  have h : S(A,m) = S(B,m) := by
    apply (signed_quadrant A p d m).segments (signed_quadrant B p d m)
    intro a b ha hb
    obtain ⟨s,l,e⟩ := loss_segments p d m a b ha hb nz
    rw [e,e,binary_areas A p d B same s l]
  have eq := congrFun (congrFun h 1) 1
  rw [unit_corner,unit_corner] at eq
  exact sub_right_injective eq

end HeightGeometry.Tower
