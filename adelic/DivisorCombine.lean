import DivisorUnion
import DivisorOrder

/-!
# The error for a divisor with arbitrary prime support

The local bound sums without a factor for the number of
primes. Subtraction of the ordinary inner product costs
at most one further copy of the same support bound.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice CompleteMetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
variable {A B S T V W : X.M.Sub Unit}
  (hs : S ≤ A) (ht : T ≤ B) (hv : V ≤ A) (hw : W ≤ B)
local notation "E(" m "," S "," V ")" => (BusemannPairing.pair (FiltrationPairing.toBusemannPairing (X.pairing m)) (indicator S) (indicator V)
  - Real.log m * dim (S ⊓ V))

include hs ht hv hw in
theorem divisor_contact_error (d : ℕ) :
    |(X.pairing d).pair (indicator (S ⊔ T)) (indicator (V ⊔ W)) -
      ((X.pairing d).pair (indicator S) (indicator V) +
       (X.pairing d).pair (indicator T) (indicator W))| ≤
        (X.pairing d).pair (indicator A) (indicator B) := by
  let u := (d : 𝓞 F)
  let J := (divisor u).support
  have all : (divisor (d : 𝓞 F)).support ⊆ J := subset_rfl
  simp only [X.pair_eq_of_subset all,GlobalLattices.pair,Filtration.pow_unit,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
  rw [← mul_add,← mul_sub,abs_mul,abs_of_nonneg v.normalizedLogNorm_pos.le]
  obtain ⟨n,ord,_⟩ := exists_divisor_eq u v
  rw [ord]
  exact mul_le_mul_of_nonneg_left
    (contact_error (X.lattices v).toIntegralStructure hs ht hv hw n) v.normalizedLogNorm_pos.le

include hs ht hv hw in
theorem divisor_excess_error (d : ℕ) :
    |E(d,S ⊔ T,V ⊔ W) - (E(d,S,V) + E(d,T,W))| ≤
      2 * (X.pairing d).pair (indicator A) (indicator B) := by
  have cap (R Q : X.M.Sub Unit) : dim (R ⊔ Q) ≤ dim R + dim Q := by
    linarith only [val_sup_add_val_inf R Q,val_nonneg (R ⊓ Q)]
  have base := intersection_error hs ht hv hw le_rfl le_rfl (cap S T) (cap V W)
  have bounded := mul_le_mul_of_nonneg_left base (Real.log_natCast_nonneg d)
  rw [← abs_of_nonneg (Real.log_natCast_nonneg d),← abs_mul,
    abs_of_nonneg (Real.log_natCast_nonneg d)] at bounded
  have lower : Real.log d * dim (A ⊓ B) ≤ (X.pairing d).pair (indicator A) (indicator B) := by
    simpa [inner_indicator_indicator] using (X.pairing d).inner_le (indicator A) (indicator B)
  have ib := abs_le.mp (bounded.trans lower)
  have localSum := abs_le.mp (divisor_contact_error hs ht hv hw d)
  rw [abs_le]
  constructor <;> linarith only [ib.1,ib.2,localSum.1,localSum.2]


end JetGeometry
