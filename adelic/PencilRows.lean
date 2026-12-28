import SplitRelation
import ScaleIndex

/-!
# Coordinates for a pencil of subspaces

Start with a triple (i,a,d). The first entry belongs to the
fixed intersection. The other entries give the two parts
of a vector in the initial complement. The lift sends the
triple to (p a,q a,i + q d). The row with coefficients
(s,−u,0) then gives the determinant times a.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
variable {O : Type} [CommRing O] {N : RankModule O}

def pencilLift (p q : O) : Matrix J J O :=
  (p • secondRow O).fromRows ((q • secondRow O).fromRows
    (firstRow O + q • (sumRow O - firstRow O)))

def pencilRow (p q : O) : Matrix Unit J O :=
  (1 : Matrix Unit Unit O).fromCols
    ((p • (1 : Matrix Unit Unit O)).fromCols (q • (1 : Matrix Unit Unit O)))

def pencilCut (u s : O) : Matrix Unit J O := s • firstRow O - u • secondRow O

theorem pencilLift_apply (p q : O) (x : J → N.Carrier) :
    (pencilLift p q).onTuples x =
      Sum.elim (p • (x ∘ Sum.inr ∘ Sum.inl))
        (Sum.elim (q • (x ∘ Sum.inr ∘ Sum.inl))
          (x ∘ Sum.inl + q • (x ∘ Sum.inr ∘ Sum.inr))) := by
  funext j
  rcases j with (a | a | a) <;>
    simp [pencilLift,firstRow,secondRow,sumRow,onTuples_fromRows,onTuples_fromCols,
      Function.comp_def]

theorem pencilRow_apply (p q : O) (x : J → N.Carrier) :
    (pencilRow p q).onTuples x = x ∘ Sum.inl +
      (p • (x ∘ Sum.inr ∘ Sum.inl) + q • (x ∘ Sum.inr ∘ Sum.inr)) := by
  simp [pencilRow,onTuples_fromCols,Function.comp_assoc]

theorem sum_pencilLift (p q : O) :
    sumRow O * pencilLift p q = pencilRow p q := by
  ext i j
  rcases j with (a | a | a) <;>
    simp [sumRow,pencilLift,firstRow,secondRow,pencilRow,Matrix.mul_apply]

theorem cut_pencilLift (u s p q : O) :
    pencilCut u s * pencilLift p q = ((p*s-q*u) • (1 : Matrix Unit Unit O)) * secondRow O := by
  ext i j
  rcases j with (a | a | a) <;>
    simp [pencilCut,sumRow,pencilLift,firstRow,secondRow,Matrix.mul_apply,
      mul_comm,sub_eq_add_neg]

theorem pencilRow_algebra {K : Type} [CommRing K] [Algebra O K] (p q : O) :
    (pencilRow p q).mapAlgebraMap K = pencilRow (algebraMap O K p) (algebraMap O K q) := by
  ext i j
  rcases j with (a | a | a) <;> simp [pencilRow] <;> rw [Algebra.smul_def,mul_one]

theorem pencilLift_algebra {K : Type} [CommRing K] [Algebra O K] (p q : O) :
    (pencilLift p q).mapAlgebraMap K = pencilLift (algebraMap O K p) (algebraMap O K q) := by
  ext i j
  rcases i with (a | a | a) <;> rcases j with (b | b | b) <;>
    simp [pencilLift,firstRow,secondRow,sumRow,Algebra.smul_def]

end JetGeometry
