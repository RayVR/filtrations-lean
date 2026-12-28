import ScalarCost
import PushDegree

/-!
# Passage from one box to another

The forward inequality only requires a row bound.
A second matrix and a common integer denominator
give equality if the two bounds agree.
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

variable {I J : Type} [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] {U : A.M.Sub J}
open AdelicModel Tensor
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)

theorem push_scaled (p : Matrix I J (𝓞 F)) (d : ℕ+) (h : IsDefinableFrom A.steps U)
    (inj : U.infKer K(p) = ⊥) {l : J → ℝ} {q : I → ℝ}
    (bound : ∀ i, (∑ j, house (p i j : F) * (l j).exp) ≤ d * (q i).exp) :
    A.boxDeg l U + cost A p U - Real.log d * dim U ≤ A.boxDeg q (U.map K(p)) := by
  have ne := AdelicModel.nonempty_fitsIn h l
  rw [sub_le_iff_le_add,← le_sub_iff_add_le]
  apply ciSup_le
  rintro ⟨D,ok⟩
  obtain ⟨E,w,e,u⟩ := push_degree A p inj D
  let G : A.Presentation (U.map K(p)) := { E with q := E.q * d }
  have fits : G.FitsIn q := by
    intro i
    change mass (E.p i) ≤ (((E.q * d:ℕ+):ℕ):ℝ) * _
    rw [w,e,PNat.mul_coe,Nat.cast_mul]
    apply (Matrix.mass_mul_le p ok i).trans
    simp only [mul_left_comm (house (_ : F)) (D.q:ℝ),← Finset.mul_sum]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i) (by positivity)
  have r := dim_map_add_dim_infKer K(p) U
  rw [inj,dim_bot,add_zero] at r
  have val : G.deg = E.deg - Real.log d * dim U := by
    unfold Presentation.deg
    change A.η E.kernel + E.index - A.η E.A -
      Real.log (((E.q*d:ℕ+):ℕ):ℝ) * dim (U.map K(p)) = _
    rw [r,PNat.mul_coe,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    ring
  rw [le_sub_iff_add_le,← sub_le_iff_le_add,← u,← val]
  exact fits.le_boxDeg

theorem left_inverse [DecidableEq J] (p : Matrix I J (𝓞 F)) (q : Matrix J I (𝓞 F))
    (d : ℕ+) (e : q*p = (d:𝓞 F) • (1 : Matrix J J (𝓞 F))) (U : A.M.Sub J) :
    U.infKer K(p) = ⊥ ∧ (U.map K(p)).infKer K(q) = ⊥ ∧
      (U.map K(p)).map K(q) = U ∧ dim (U.map K(p)) = dim U := by
  have inv : (U.map K(p)).map K(q) = U := by
    rw [Sub.map_map,show K(q) * K(p) = K(q*p) from Matrix.map_mul.symm,e,
      scalar_on A (Nat.cast_ne_zero.mpr d.pos.ne')]
  have k := dim_map_add_dim_infKer K(p) U
  have t := dim_map_add_dim_infKer K(q) (U.map K(p))
  rw [inv] at t
  have zero {R : Type} [Fintype R] (Z : A.M.Sub R) (r : dim Z ≤ 0) : Z = ⊥ :=
    (MetricLattice.eq_of_le_of_val_le bot_le (r.trans_eq dim_bot.symm)).symm
  have s : 0 ≤ dim (U.infKer K(p)) := dim_bot.symm.le.trans (dim_mono bot_le)
  have g : 0 ≤ dim ((U.map K(p)).infKer K(q)) := dim_bot.symm.le.trans (dim_mono bot_le)
  exact ⟨zero _ (by linarith only [k,t,g]),zero _ (by linarith only [k,t,s]),inv,
    by linarith only [k,t,s,g]⟩

end HeightGeometry.Tower
