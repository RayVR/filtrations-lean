import Depth
import New.Model.Adelic.Main
import New.Model.Adelic.Degree.SlopeInequality

/-!
# How many congruence solutions lift?

Fix a matrix t and a subspace S. At a given place, retain m digits
of those solutions which lift through k further digits. The resulting
lattices decrease to the reduction of the exact kernel when the local
index is finite. The height controls the error at all places at once.

The ambient objects and the index identity are those of the public
number field proof. No discrete rank or choice of basis is assumed.
-/

noncomputable section
open ValuedModule RankModule MetricLattice Matrix PlaceModule Filter Topology Finset
open NumberField IsDedekindDomain

namespace Multiplicity

section Local

variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : PlaceModule R} {M : RankModule K}
  (L : P.IntegralStructure O M) (t : Matrix κ ι O) (S : M.Sub ι)

/-- Solve at depth m + k and retain the first m digits. -/
def lifts (m k : ℕ) : P.Sub ι :=
  (L.lattice S (m + k)).infComap (t.mapAlgebraMap R) (P.ball (m + k : ℕ) κ) ⊔ P.ball m ι

theorem kernel_le (m k : ℕ) :
    L.lattice (S.infKer (t.mapAlgebraMap K)) m ≤ lifts L t S m k :=
  L.lattice_infKer_le_sup_ball t S m k

theorem lifts_antitone (m : ℕ) : Antitone (lifts L t S m) := by
  intro k l h
  have hml : m + k ≤ m + l := Nat.add_le_add_left h m
  have sub : L.lattice S (m + l) ≤ L.lattice S (m + k) :=
    le_sup_left.trans_eq ((L.isRay S).sup_ball hml)
  exact sup_le_sup (Sub.infComap_mono sub (ball_antitone (Nat.cast_le.mpr hml))) le_rfl

/-- The index difference is the length of the extra liftable solutions. -/
theorem distance (m k : ℕ) :
    dist (lifts L t S m k) (L.lattice (S.infKer (t.mapAlgebraMap K)) m) =
      L.truncatedIndex t S (m + k) - L.truncatedIndex t S k := by
  rw [dist_comm, dist_of_le (kernel_le L t S m k)]
  exact (L.truncatedIndex_add_sub t S).symm

/-- The marginal index is the excess at one digit. -/
def tail : ℕ → ℝ := fwdDiff 1 (L.truncatedIndex t S)

theorem tail_nonneg (k : ℕ) : 0 ≤ tail L t S k :=
  sub_nonneg.mpr (L.truncatedIndex_mono t S (Nat.le_succ k))

/-- The truncated index is discretely concave. -/
theorem tail_antitone : Antitone (tail L t S) := by
  intro k l h
  unfold tail fwdDiff
  rw [Nat.add_comm k, Nat.add_comm l, L.truncatedIndex_add_sub, L.truncatedIndex_add_sub]
  exact sub_le_sub (val_mono (lifts_antitone L t S 1 h)) le_rfl

/-- The depth profile is a real-valued multiplicity distribution.
The entry at k refers to death at depth k + 1. -/
def multiplicity : ℕ → ℝ := Depth.mass (L.truncatedIndex t S)

theorem multiplicity_nonneg (k : ℕ) : 0 ≤ multiplicity L t S k :=
  sub_nonneg.mpr (tail_antitone L t S (Nat.le_succ _))

theorem at_zero : L.truncatedIndex t S 0 = 0 := by
  apply le_antisymm _ (L.truncatedIndex_nonneg t S 0)
  rw [IntegralStructure.truncatedIndex, sub_nonpos]
  apply val_mono
  refine le_trans ?_ (Sub.right_le_mapSup ..)
  simpa using ((L.isRay (S.map (t.mapAlgebraMap K))).mem_Icc 0).2

theorem sum_tail (m : ℕ) :
    ∑ i ∈ range m, tail L t S i = L.truncatedIndex t S m :=
  Depth.increments (at_zero L t S) m

theorem add_tail (m k : ℕ) :
    ∑ i ∈ range m, tail L t S (k + i) =
      L.truncatedIndex t S (m + k) - L.truncatedIndex t S k := by
  rw [Nat.add_comm m k, ← sum_tail, ← sum_tail, sum_range_add, add_sub_cancel_left]

/-- The proportion of the index left after k more digits is at most m/(m+k).
This form also applies when both parameters are zero. -/
theorem distance_bound (m k : ℕ) :
    (↑m + ↑k : ℝ) * dist (lifts L t S m k) (L.lattice (S.infKer (t.mapAlgebraMap K)) m) ≤
      m * L.truncatedIndex t S (m + k) := by
  have lo : (k : ℝ) * tail L t S k ≤ L.truncatedIndex t S k := by
    rw [← sum_tail]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range k) fun i hi =>
        tail_antitone L t S (mem_range.mp hi).le)
  have hi : L.truncatedIndex t S (m + k) - L.truncatedIndex t S k ≤
      (m : ℝ) * tail L t S k := by
    rw [← add_tail]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range m) fun i _ => tail_antitone L t S (Nat.le_add_right k i))
  rw [distance]
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) m)]

variable (hf : L.HasFiniteIndex t S)
include hf

theorem hasSum_tail : HasSum (tail L t S) (L.index t S) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (tail_nonneg L t S)]
  simp_rw [sum_tail]
  exact tendsto_atTop_ciSup (L.truncatedIndex_mono t S) hf

/-- At any fixed depth, the solutions that lift arbitrarily far converge
in the lattice metric to the exact kernel at that depth. -/
theorem lifts_limit (m : ℕ) :
    Tendsto (lifts L t S m) atTop (𝓝 (L.lattice (S.infKer (t.mapAlgebraMap K)) m)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [distance]
  have h := tendsto_atTop_ciSup (L.truncatedIndex_mono t S) hf
  have tr : Tendsto (fun k : ℕ => m + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k m) tendsto_id
  simpa only [Function.comp_def, sub_self] using (h.comp tr).sub h

/-- A lattice lies in the kernel reduction if and only if it lies in
every finite projection of a deeper congruence solution. -/
theorem kernel_isGLB (m : ℕ) : IsGLB (Set.range (lifts L t S m))
    (L.lattice (S.infKer (t.mapAlgebraMap K)) m) := by
  constructor
  · rintro _ ⟨k,rfl⟩
    exact kernel_le L t S m k
  intro X hX
  exact ge_of_tendsto' (lifts_limit L t S hf m) (fun k => hX ⟨k,rfl⟩)

theorem tail_zero : Tendsto (tail L t S) atTop (𝓝 0) :=
  (hasSum_tail L t S hf).summable.tendsto_atTop_zero

/-- The lost amount at each subsequent digit sums to the present excess. -/
theorem hasSum_multiplicity (k : ℕ) :
    HasSum (fun i => multiplicity L t S (k + i)) (tail L t S k) := by
  have h := Depth.tail (L.truncatedIndex_mono t S) (tail_antitone L t S) k
  rw [Depth.residual_zero (at_zero L t S) (L.truncatedIndex_mono t S) hf, sub_zero] at h
  exact h

/-- The entire local index is the first moment of the depth distribution. -/
theorem hasSum_moment :
    HasSum (fun i : ℕ => ((i : ℝ) + 1) * multiplicity L t S i) (L.index t S) :=
  Depth.first_moment (at_zero L t S) (L.truncatedIndex_mono t S) (tail_antitone L t S) hf

/-- Every finite index can be recovered from the depth distribution.
Clipping at m records the number of visible digits of each elementary divisor. -/
theorem hasSum_clipped (m : ℕ) :
    HasSum (fun i : ℕ => (↑(min (i + 1) m) : ℝ) * multiplicity L t S i)
      (L.truncatedIndex t S m) := by
  have h := Depth.clipped (at_zero L t S) (L.truncatedIndex_mono t S) (tail_antitone L t S) m
  rw [Depth.residual_zero (at_zero L t S) (L.truncatedIndex_mono t S) hf, mul_zero,
    sub_zero] at h
  exact h

end Local

section Global

variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
  (A : AdelicModel F) (B : A.Definable) (t : Matrix κ B.ι (𝓞 F))

/-- The convergence estimate holds simultaneously over every finite set of primes.
Neither the residue degree nor the dimension needs a separate bound. -/
theorem total_error (s : Finset (HeightOneSpectrum (𝓞 F))) (m k : ℕ) :
    (↑m + ↑k : ℝ) * (∑ v ∈ s, v.normalizedLogNorm *
      dist (lifts (A.lattices v).toIntegralStructure t B.sub m k)
        ((A.lattices v).lattice (B.infKer t).sub m)) ≤
      m * (A.η B + t.hadamardSize - A.η (B.infKer t)) := by
  have h := (le_sub_iff_add_le'.mpr (A.η_infKer_add_le B t s (m + k)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))
  rw [GlobalLattices.index, mul_sum, mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm, mul_left_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_left (distance_bound ..) v.normalizedLogNorm_pos.le

/-- The height also controls the full first moments at all places. -/
theorem global_moment (s : Finset (HeightOneSpectrum (𝓞 F))) :
    (∑ v ∈ s, v.normalizedLogNorm * ∑' i : ℕ,
      ((i : ℝ) + 1) * multiplicity (A.lattices v).toIntegralStructure t B.sub i) ≤
      A.η B + t.hadamardSize - A.η (B.infKer t) := by
  let p : A.Presentation (B.sub.map (t.mapAlgebraMap F)) := ⟨B, t, 1, rfl⟩
  refine le_trans (le_of_eq ?_) (p.sum_mul_index_le s)
  refine sum_congr rfl fun v _ => congrArg (v.normalizedLogNorm * ·) ?_
  exact (hasSum_moment _ t B.sub (p.hasFiniteIndex v)).tsum_eq

/-- The bounds are realized over every number field by the public existence theorem. -/
theorem realized (F : Type) [Field F] [NumberField F] :
    ∃ A : AdelicModel F, ∀ (B : A.Definable) {κ : Type} [Fintype κ]
      (t : Matrix κ B.ι (𝓞 F)) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ),
      IsGLB (Set.range (lifts (A.lattices v).toIntegralStructure t B.sub m))
        ((A.lattices v).lattice (B.infKer t).sub m) := by
  obtain ⟨A⟩ := AdelicModel.nonempty F
  refine ⟨A, ?_⟩
  intro B κ _ t v m
  exact kernel_isGLB _ t B.sub
    ⟨_, Set.forall_mem_range.mpr (A.truncatedIndex_le B t v)⟩ m

end Global

end Multiplicity
