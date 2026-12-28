import SiteRelabel

/-!
# Any dyadic number of copies

Repeated equal rotations produce a particular arrangement
of copies. An injection of the sites transports that
arrangement to any prescribed disjoint set of copies.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Filter
open scoped NNReal

namespace HeightGeometry.Frame
local notation "Vec" => (Site →₀ ℝ)


theorem packed (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (e : I × ℕ ≃ ℕ),
      Fintype.card I = 2^k ∧ ∀ ξ : Vec, ∃ g : Symmetry,
      g • NNReal.sqrt (2^k) • ofCoeffs ξ =
        ofCoeffs (∑ i, move (slot e.toEmbedding i) ξ) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,Equiv.punitProd ℕ,by simp,fun ξ => ⟨1,?_⟩⟩
    simp only [pow_zero,NNReal.sqrt_one,one_smul,Fintype.sum_unique]
    change ofCoeffs ξ = ofCoeffs (Finsupp.mapDomain id ξ)
    simp
  | succ k ih =>
    obtain ⟨I,fi,e,n,build⟩ := ih
    let t := (Equiv.prodAssoc (Fin 2) I ℕ).trans
      (((Equiv.refl (Fin 2)).prodCongr e).trans parity)
    refine ⟨Fin 2 × I,inferInstance,t,by simp [n,pow_succ'],fun ξ => ?_⟩
    obtain ⟨g,hg⟩ := build ξ
    obtain ⟨r,hr⟩ := double (∑ i, move (slot e.toEmbedding i) ξ)
    refine ⟨r*g,?_⟩
    rw [pow_succ',NNReal.sqrt_mul,mul_smul,mul_smul,smul_comm g,hg,hr,Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => move_twice (slot e.toEmbedding i) (indexCopy a) ξ

theorem arranged {J : Type} [Fintype J] (f : J × ℕ ↪ ℕ) (ξ : Vec)
    {k : ℕ} (n : Fintype.card J = 2^k) :
    ∃ g : Symmetry, g • NNReal.sqrt (2^k) • ofCoeffs ξ =
      ofCoeffs (∑ j, move (slot f j) ξ) := by
  obtain ⟨I,fi,e,card,build⟩ := packed k
  obtain ⟨g,hg⟩ := build ξ
  let p : I ≃ J := Fintype.equivOfCardEq (card.trans n.symm)
  let q := e.symm.toEmbedding.trans
    ((p.toEmbedding.prodMap (.refl ℕ)).trans f)
  obtain ⟨u,hu⟩ := move_profile q (∑ i, move (slot e.toEmbedding i) ξ)
  refine ⟨Symmetry.ofLocalPerm u * g,?_⟩
  rw [mul_smul,hg]
  refine hu.trans ?_
  rw [map_sum]
  congr 1
  refine Fintype.sum_equiv p _ _ fun i => ?_
  rw [move_twice]
  have slots : (slot e.toEmbedding i).trans q = slot f (p i) := by
    ext l
    change f (p (e.symm (e (i,l))).1,(e.symm (e (i,l))).2) = f (p i,l)
    rw [e.symm_apply_apply]
  rw [slots]

/-- The copies for all finite sums live in a single frame. -/
def copy (ξ : Vec) (i : ℕ) : Vec := move (slot Nat.pairEquiv.toEmbedding i) ξ

theorem copies (s : Finset ℕ) (ξ : Vec) {k : ℕ} (n : s.card = 2^k) :
    ∃ g : Symmetry, g • NNReal.sqrt (2^k) • ofCoeffs ξ = ofCoeffs (∑ i ∈ s, copy ξ i) := by
  let f := ((Function.Embedding.subtype (· ∈ s)).prodMap (.refl ℕ)).trans Nat.pairEquiv.toEmbedding
  obtain ⟨g,hg⟩ := arranged f ξ (k := k) (by simpa using n)
  refine ⟨g,hg.trans ?_⟩
  exact congrArg ofCoeffs (s.sum_attach (copy ξ))

end HeightGeometry.Frame
