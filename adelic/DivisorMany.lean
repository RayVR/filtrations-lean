import DivisorCombine

/-!
# One divisor on a finite family

Each summand has an ambient subspace and a second space
that contains all the other summands. The two spaces
need not be complementary or definable.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
variable {ι : Type} {A B Y Z : ι → X.M.Sub Unit}
  (hy : ∀ i, Y i ≤ A i) (hz : ∀ i, Z i ≤ A i)
  (rest : ∀ i j, i ≠ j → A j ≤ B i)
local notation "E(" m "," S "," V ")" => (BusemannPairing.pair (FiltrationPairing.toBusemannPairing (X.pairing m)) (indicator S) (indicator V)
  - Real.log m * dim (S ⊓ V))

theorem definable_sup {W : ι → X.M.Sub Unit}
    (hw : ∀ i, IsDefinableFrom X.steps (W i)) (s : Finset ι) :
    IsDefinableFrom X.steps (s.sup W) :=
  Finset.sup_induction .bot (fun _ u _ v => u.sup v) (fun i _ => hw i)

include hy hz rest in
theorem divisor_many (s : Finset ι) (d : ℕ) :
    |E(d,s.sup Y,s.sup Z) - ∑ i ∈ s, E(d,Y i,Z i)| ≤
      ∑ i ∈ s, 2 * (X.pairing d).pair (indicator (A i)) (indicator (B i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dim_bot]
  | @insert i s hi ih =>
    have inc : s.sup A ≤ B i := Finset.sup_le fun j hj =>
      rest i j (by rintro rfl; exact hi hj)
    have left := (Finset.sup_mono_fun (s := s) fun j _ => hy j).trans inc
    have right := (Finset.sup_mono_fun (s := s) fun j _ => hz j).trans inc
    have e := abs_le.mp (divisor_excess_error (hy i) left (hz i) right d)
    have f := abs_le.mp ih
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sup_insert,Finset.sup_insert,abs_le]
    constructor <;> linarith only [e.1,e.2,f.1,f.2]

include hy hz rest in
theorem divisor_many_lower (s : Finset ι) {m : ι → ℕ} {d : ℕ} (pos : 0 < d)
    (dvd : ∀ i, m i ∣ d) :
    ∑ i ∈ s, E(m i,Y i,Z i) ≤ E(d,s.sup Y,s.sup Z) +
      ∑ i ∈ s, 2 * (X.pairing d).pair (indicator (A i)) (indicator (B i)) := by
  have bound := (abs_sub_le_iff.mp (divisor_many hy hz rest s d)).2
  have inc := Finset.sum_le_sum fun i (_ : i ∈ s) =>
    divisor_increases (X := X) pos (dvd i) (Y i) (Z i)
  linarith only [bound,inc]

end JetGeometry
