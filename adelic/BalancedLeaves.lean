import SequenceIndices
import CoefficientFlat

/-!
# A balanced tree of copies

One rotation acts on every point of the generated
cone. A binary tree of equal rotations gives the
normalized sum of its leaves. A local permutation
may move the leaves into a common flat before the
probability space reads their values.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "emb(" x "," y ")" => (C(0,x) ∔ C(1,y))

namespace ProfileSum
open Set Function Filter
variable {e f : ℕ ↪ ℕ} {σ τ : Symmetry}

open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration FlatLaw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (G.M.Sub Unit)} {E : G.M.Sub Unit → Set Ω}
  (h : Law D P E) (flat : IsFlat {x : G.M.Filtration | x.StepsIn D})
local notation "r(" x ")" => (FlatLaw.read E x)
local notation "size(" k ")" => (NNReal.sqrt ((2:ℝ≥0)^k))
local notation "double(" a "," k "," x ")" => (a • (size(k) • x))
local notation "valAt(" a "," x ")" => (FlatLaw.read E (a • x))


theorem double_scale :
    ∃ a : UnitPair, ∀ (k : ℕ) (x : G.M.Filtration), ProfileSum G x →
      double((Symmetry.rotation a),(k+1),x) = emb((size(k) • x),(size(k) • x)) := by
  obtain ⟨a,p,q⟩ := UnitPair.exists_mul_sqrt_eq 1 1
  simp only [one_add_one_eq_two,NNReal.sqrt_one] at p q
  refine ⟨a,fun k x u => ?_⟩
  rw [u.stable.rotation_smul,pow_succ',NNReal.sqrt_mul,← mul_assoc,p,one_mul,← mul_assoc,q,one_mul]

include h flat in
theorem balanced (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (e : I × ℕ ≃ ℕ) (p : I → Symmetry) (σ : Symmetry),
    Fintype.card I = 2^k ∧ (∀ i, Carries (slot e.toEmbedding i) (p i)) ∧
    ∀ {x : G.M.Filtration}, ProfileSum G x → ∀ τ : Symmetry,
      (∀ i, (τ • p i • x).StepsIn D) →
      (τ • double(σ,k,x)).StepsIn D ∧
      r((τ • double(σ,k,x))) =ᵐ[P] fun ω => ∑ i, r((τ • p i • x)) ω := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,Equiv.punitProd ℕ,fun _ => 1,1,by simp,fun _ => Carries.id,
      fun {x} _ τ l => ?_⟩
    simpa using And.intro (l ()) (Filter.EventuallyEq.rfl (f := r((τ • x))) (l := ae P))
  | succ k ih =>
    obtain ⟨I,fi,e,p,σ,n,c,build⟩ := ih
    let t := (Equiv.prodAssoc (Fin 2) I ℕ).trans
      (((Equiv.refl (Fin 2)).prodCongr e).trans parity)
    obtain ⟨b,eq⟩ := double_scale (G := G)
    refine ⟨Fin 2 × I,inferInstance,t,(fun j => Symmetry.copy j.1 * p j.2),
      Symmetry.rotation b * σ,by simp [n,pow_succ'],fun j =>
      (c j.2).trans (Carries.branch j.1),fun {x} u τ onLeaves => ?_⟩
    have each (a : Fin 2) := build u (τ * Symmetry.copy a)
      (fun i => by simpa only [mul_smul] using onLeaves (a,i))
    simp only [mul_smul] at each
    have a := (each 0).1
    have d := (each 1).1
    have label : τ • double((Symmetry.rotation b * σ),(k+1),x) =
        τ • C(0,double(σ,k,x)) ∔ τ • C(1,double(σ,k,x)) := by
      rw [mul_smul,smul_comm σ,eq _ _ (u.image σ),group_smul_coneAdd,smul_comm σ]
    rw [label]
    have l : (τ • C(0,double(σ,k,x)) ∔ τ • C(1,double(σ,k,x))).StepsIn D :=
      flat.coneAdd_mem a d
    refine ⟨l,?_⟩
    filter_upwards [h.add a d l (one G),(each 0).2,(each 1).2] with ω s e₀ e₁
    rw [s,e₀,e₁,Fintype.sum_prod_type,Fin.sum_univ_two]
    simp only [mul_smul]

end ProfileSum
end HeightGeometry.Frame
