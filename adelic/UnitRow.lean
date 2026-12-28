import SplitRows
import New.Model.Adelic.Lattices.Defs

/-!
# Scaling a summand by a local unit

If t is one modulo the prime, its image has an inverse at
every depth. Hence the rows (1,1) and (t,1) have the same
image on the reduced direct sum at every depth.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix PlaceModule MetricLattice
namespace JetGeometry

variable {O R : Type} [CommRing O] [CommRing R]

theorem scaleRow_image {M : RankModule O} (A D : M.Sub Unit) (t : O) :
    (A.directSum D).map (scaleRow t) = A.map (t • (1 : Matrix Unit Unit O)) ⊔ D := by
  let I := (1 : Matrix Unit Unit O)
  have eq := Sub.map_directSum_mul_fromCols A I (t • I) D I
  simpa only [scaleRow,I,mul_one,Sub.map_one,Sub.mapSup_eq] using eq

theorem scalar_image_le {M : RankModule O} (A : M.Sub Unit) (t : O) :
    A.map (t • (1 : Matrix Unit Unit O)) ≤ A :=
  Sub.map_le_iff_mem_hom.mpr (Submodule.smul_mem _ t (M.one_mem A))

theorem scalar_image_unit {M : RankModule O} (A : M.Sub Unit) {t s : O}
    (inverse : A.map ((s*t) • (1 : Matrix Unit Unit O)) = A) :
    A.map (t • (1 : Matrix Unit Unit O)) = A := by
  refine le_antisymm (scalar_image_le A _) ?_
  have le := scalar_image_le (A.map (t • (1 : Matrix Unit Unit O))) s
  rwa [Sub.map_map,Matrix.smul_mul,one_mul,smul_smul,inverse] at le

theorem scalar_image_one {N : ValuedModule R} [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)]
    {n : ℕ} [NeZero n] {W : N.Subquotient n} {ℓ : O →+* R ⧸ W.annihilator}
    (A : (W.rankModule ℓ).Sub Unit) {c : O} (one : ℓ c = 1) :
    A.map (c • (1 : Matrix Unit Unit O)) = A := by
  have eq : (c • (1 : Matrix Unit Unit O)).map ℓ =
      (1 : Matrix Unit Unit R).map (Ideal.Quotient.mk W.annihilator) := by
    ext i j
    cases i
    cases j
    simp [one]
  have eq' : (1 : Matrix Unit Unit O).map ℓ =
      (1 : Matrix Unit Unit R).map (Ideal.Quotient.mk W.annihilator) := by simp
  have l := Subquotient.coe_mapSup (A := A) (B := (⊥ : (W.rankModule ℓ).Sub Unit)) eq
  have r := Subquotient.coe_mapSup (A := A) (B := (⊥ : (W.rankModule ℓ).Sub Unit)) eq'
  exact Eq.trans (b := A.map (1 : Matrix Unit Unit O))
    (Subtype.ext (l.trans r.symm)) (Sub.map_one A)

variable {F : Type} [Field F] {G : GaussianModel F}
  {v : HeightOneSpectrum (𝓞 F)} (L : LocalLattices G v)

theorem row_image_at_prime (A D : G.M.Sub Unit) (n : ℕ) [NeZero n] {t : 𝓞 F}
    (unit : 1 - t ∈ v.asIdeal) :
    ((L.reduction n).app (A.directSum D)).map (scaleRow t) =
      ((L.reduction n).app (A.directSum D)).map (scaleRow 1) := by
  let I := (L.place.ballInterval n).annihilator
  let ℓ := algebraMap (𝓞 F) (_ ⧸ I)
  let s := ∑ i ∈ Finset.range n, (1-t)^i
  have kill : ℓ ((1-t)^n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (L.pow_le_annihilator n (Ideal.pow_mem_pow unit n))
  have one : ℓ (s*t) = 1 := by
    have mul : s*t = 1-(1-t)^n := by
      have eq := geom_sum_mul (1-t) n
      dsimp only [s]
      linear_combination -eq
    rw [mul,map_sub,map_one,kill,sub_zero]
  have fix := scalar_image_one (N := L.place.toValuedModule) (W := L.place.ballInterval n)
    (ℓ := ℓ) ((L.reduction n).app A) one
  have eq := scalar_image_unit ((L.reduction n).app A) (t := t) (s := s) fix
  rw [(L.reduction n).isLax.map_directSum,scaleRow_image,scaleRow_image,eq,one_smul,Sub.map_one]

end JetGeometry
