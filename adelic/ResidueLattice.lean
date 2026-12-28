import QuotientFrame
import Lib.Probability.LatticeBox

/-!
# A cofinal sequence of quotients of a free abelian group

Every subgroup of finite index d contains the multiples of d.
Use the factorials to obtain one nested sequence that refines
all the finite quotients.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {Λ : Type} [AddCommGroup Λ]
  {H J N : AddSubgroup Λ} {u : SampleSpace → Λ}
open Module LatticeBox
open scoped Pointwise

variable {ι : Type} [Fintype ι] (b : Basis ι ℤ Λ)

def multiples (Λ : Type) [AddCommGroup Λ] (n : ℕ) : AddSubgroup Λ :=
  n • (⊤ : AddSubgroup Λ)

theorem mem_multiples {x : Λ} {n : ℕ} : x ∈ multiples Λ n ↔ ∃ y, x = n • y := by
  simp [multiples,AddSubgroup.mem_smul_pointwise_iff_exists,eq_comm]

include b in
theorem multiples_index (n : ℕ) (hn : 0 < n) :
    (multiples Λ n).index = n ^ Fintype.card ι := by
  have eq : multiples Λ n = (coordMod b n).ker := by
    ext
    rw [mem_multiples,AddMonoidHom.mem_ker,coordMod_eq_zero_iff]
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [eq,AddSubgroup.index_eq_card,Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (coordMod_surjective b n)).toEquiv,
    Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card]

include b in
theorem multiples_finite (n : ℕ) (hn : 0 < n) : (multiples Λ n).FiniteIndex := by
  refine ⟨?_⟩
  rw [multiples_index b n hn]
  exact pow_ne_zero _ hn.ne'

theorem multiples_le {m n : ℕ} (dv : n ∣ m) : multiples Λ m ≤ multiples Λ n := by
  intro x hx
  obtain ⟨y,rfl⟩ := mem_multiples.mp hx
  obtain ⟨d,rfl⟩ := dv
  exact mem_multiples.mpr ⟨d • y,mul_smul n d y⟩

theorem index_kills {m : ℕ} (dv : H.index ∣ m) : multiples Λ m ≤ H := by
  intro x hx
  obtain ⟨y,rfl⟩ := mem_multiples.mp (multiples_le dv hx)
  exact H.nsmul_index_mem y

def depth (Λ : Type) [AddCommGroup Λ] (n : ℕ) : AddSubgroup Λ :=
  multiples Λ n.factorial

theorem depth_anti : Antitone (depth Λ) :=
  fun _ _ h => multiples_le (Nat.factorial_dvd_factorial h)

include b in
theorem depth_finite (n : ℕ) : (depth Λ n).FiniteIndex :=
  multiples_finite b _ (Nat.factorial_pos n)

theorem cofinal (H : AddSubgroup Λ) [H.FiniteIndex] : depth Λ H.index ≤ H :=
  index_kills (Nat.dvd_factorial AddSubgroup.index_pos le_rfl)

end HeightGeometry.Observations
