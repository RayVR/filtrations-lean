import SupportDeletion

/-!
# Joining two presentations of the same subspace

The two denominators can differ. The corresponding term
in the degree inequality vanishes because the two images
coincide. The remaining cost is the increase in the logarithm
of the second denominator when the first is added to it.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}

theorem joint_presentation {P Q : A.Presentation S} (first : P.FitsIn l)
    (second : Q.FitsIn l) {k : ℕ} (del : SurvivesDeletion P k) :
    ∃ R T : A.Presentation S, R.FitsIn l ∧ T.FitsIn l ∧
      R.q = P.q + Q.q ∧ SurvivesDeletion R (k+1) ∧
      (SurvivesDeletion Q k → SurvivesDeletion T k) ∧
      (∀ m, VanishesOnSupports P m → VanishesOnSupports T (m+1)) ∧
      P.deg + Q.deg ≤ T.deg + R.deg +
        (Real.log (P.q + Q.q : ℝ) - Real.log (Q.q : ℝ)) * dim S := by
  classical
  let t := (1 : Matrix ι ι (𝓞 F))
  let V := P.mapSup t Q
  let Z := P.infComap t Q
  have sum_eq : S.mapSup (t.mapAlgebraMap F) S = S := by simp [t]
  have inter_eq : S.infComap (t.mapAlgebraMap F) S = S := by simp [t]
  have law : P.deg + Q.deg ≤ Z.deg + V.deg := by
    have h := P.deg_add_deg_le (s := ∅) (t := t) (x := 0) (z := 0) Q (by simp)
    have zero : dim (S.mapSup (t.mapAlgebraMap F) S) - dim S = 0 :=
      sub_eq_zero.mpr (congrArg dim sum_eq)
    simpa only [GlobalLattices.pair,Finset.sum_empty,add_zero,zero,mul_zero] using h
  have fitZ : Z.FitsIn l := by simpa [Z,Presentation.FitsIn] using first
  have combined : ((P.A.directSum Q.A).infKer (P.p.fromCols Q.p)).sub.map
      ((P.p.fromCols (0 : Matrix ι Q.A.ι (𝓞 F))).mapAlgebraMap F) = S := by
    simpa only [Z,t,Presentation.infComap,Presentation.mapSup,Presentation.kernel,Matrix.one_mul]
      using Z.map_eq.trans inter_eq
  let T : A.Presentation S := ⟨(P.A.directSum Q.A).infKer (P.p.fromCols Q.p),
    P.p.fromCols 0,P.q,combined⟩
  have equal : Z.deg = T.deg := by
    simp only [Presentation.deg,Presentation.index,Presentation.kernel,Z,Presentation.infComap,
      Presentation.mapSup,T]
    rw [show t * P.p = P.p from Matrix.one_mul _,congrArg dim inter_eq]
  have image : (P.A.directSum Q.A).sub.map ((P.p.fromCols Q.p).mapAlgebraMap F) = S := by
    simpa only [V,t,Presentation.mapSup,Matrix.one_mul] using V.map_eq.trans sum_eq
  let R : A.Presentation S := ⟨P.A.directSum Q.A,P.p.fromCols Q.p,P.q+Q.q,image⟩
  have fit (i) : mass (R.p i) ≤ R.q * (l i).exp := by
    have h := add_le_add (first i) (second i)
    rw [← add_mul] at h
    simpa [R] using h
  have change : V.deg = R.deg + (Real.log (P.q + Q.q : ℝ) - Real.log (Q.q : ℝ)) * dim S := by
    simp only [Presentation.deg,Presentation.index,Presentation.kernel,V,Presentation.mapSup,R]
    rw [show t * P.p = P.p from Matrix.one_mul _,congrArg dim sum_eq]
    push_cast
    ring
  refine ⟨R,T,fit,fitZ,rfl,add_deletion del Q _ image,
    intersection_deletion combined del,fun _ h => intersection_support combined h (empty_support Q),?_⟩
  linarith only [law,equal,change]

end JetGeometry
