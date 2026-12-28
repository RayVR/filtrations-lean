import ProjectionLoss
import New.Foundations.Place.Pairing

/-!
# The adic flag on a reduced subspace

The adic flag on a reduced subspace has the same mean
per unit of rank as the flag on the ambient space.
Every integral row respects these flags.
-/

noncomputable section
open NumberField RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι : Type} [Fintype ι]

section Bounds

variable {U V : Type*} [CompleteMetricLattice U] [CompleteMetricLattice V]
  {x y : RealFiltration U} {B : ℝ}

theorem bound_image (f : MetricLatticeHom U V) (b : x.IsBounded B) :
    (x.map f).IsBounded B := by
  constructor
  · simpa only [RealFiltration.map_const] using RealFiltration.map_mono f b.1
  simpa only [RealFiltration.map_const] using RealFiltration.map_mono f b.2

theorem bound_restriction (S : U) (b : x.IsBounded B) : (x.restrict S).IsBounded B := by
  refine ⟨const_le_iff.mpr (Subtype.ext ?_),le_const_iff.mpr fun a ha => Subtype.ext ?_⟩
  · change S ⊓ x.step (-B) = S
    rw [const_le_iff.mp b.1,inf_top_eq]
  change S ⊓ x.step a = ⊥
  rw [b.bot a ha,inf_bot_eq]

theorem bound_sum (bx : x.IsBounded B) (by' : y.IsBounded B) :
    (x ∔ y).IsBounded (2 * B) := by
  have same (c : ℝ) : (const c : RealFiltration U) ∔ const c = const (c + c) := by
    rw [coneAdd_const,const,shift_shift,const]
  refine ⟨?_,?_⟩
  · simpa only [same,two_mul,neg_add] using coneAdd_mono bx.1 by'.1
  simpa only [same,two_mul] using coneAdd_mono bx.2 by'.2

end Bounds

theorem adic_bounded (n : ℕ) [NeZero n] :
    (P.adicFiltration O ι n).IsBounded n := by
  have bounds : P.adicFiltration O ι n ∈
      Set.Icc (const (-n)) (const (0 : ℕ)) := ofInt_mem_Icc ..
  exact ⟨bounds.1,bounds.2.trans (const_mono (by simp))⟩

theorem adic_mean (n : ℕ) [NeZero n] (G : M.Sub ι) :
    ((P.adicFiltration O ι n).restrict ((L.reduction n).app G)).mean =
      meanAdicJump n * dim G := by
  rw [mean_restrict]
  simpa only [RealFiltration.map_indicator,mean_indicator] using!
    L.inner_map_adicFiltration n (indicator G)

include L in
theorem adic_unit_mean (n : ℕ) [NeZero n] :
    (P.adicFiltration O Unit n).mean = meanAdicJump n := by
  have eq := adic_mean L n (⊤ : M.Sub Unit)
  rwa [mean_restrict,Reduction.app_top,inner_indicator_top,dim_top,
    Fintype.card_unit,Nat.cast_one,mul_one] at eq

theorem adic_step_row (n : ℕ) [NeZero n] (p : Matrix Unit ι O)
    (G : (P.adicQuotient O n).Sub ι) (a : ℝ) :
    (((P.adicFiltration O ι n).restrict G).step a).val.map p ≤
      (P.adicFiltration O Unit n).step a := by
  apply le_trans (Sub.map_mono p (inf_le_right : G ⊓ (P.adicFiltration O ι n).step a ≤ _))
  rw [adicFiltration_eq_pow]
  exact Sub.map_le_iff_mem_hom.mpr (by
    simpa only [Sub.pow_unit] using! Sub.mem_pow_hom_pow p ((P.adicFiltration O Unit n).step a))

end JetGeometry
