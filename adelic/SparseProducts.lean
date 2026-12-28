import SparseSegments

/-!
# Stable deficits recover every local image at one prime

It suffices to compare tests for which both deficits take
constant values beyond some depth at this prime alone.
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

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
local notation "full" => (Real.log d * Fintype.card I)
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
variable (B : AdelicModel F) (m : J → Mark)

local notation "τ(" t "," x "," y ")" =>
  (ite (0 < (t:ℝ)) (x*t) (y*t))
local notation "columns(" A "," m "," x "," y ")" =>
  (fun j => mark A (Prod.fst (m j),τ((Prod.snd (m j)),x,y)))
local notation "free₀" => (fun _ : I => ((0,0) : Mark))
local notation "twice₀(" m ")" => (Sum.elim (Sum.elim m free₀) free₀)
variable [DecidableEq I] {a b : 𝓞 F} {n : ℕ} [NeZero n]
  (ha : a ≠ 0) (u : divisor a v = n) (hb : b ∈ v.asIdeal^n)
  (away : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
    (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0))
local notation "q₀" => (withScalars p a b)
local notation "S(" A "," m ")" => (signedLoss A q₀ d twice₀(m))
local notation "score(" A "," m "," c "," e ")" =>
  (∫ t in Ioo (0:ℝ) 1, S(A,m) (c*t) (e*(1-t)))
variable {S : Set (𝓞 F)} (hs : 1 ∈ S) (gen : AddSubgroup.closure S = ⊤)

include hs gen in
omit [DecidableEq I] in
theorem sparse_products
    (same : ∀ {R K : Type} [Fintype R] [Fintype K] (Q : Matrix R K (𝓞 F)),
      Function.Surjective Q.mulVec → RowWidth S 3 Q → ∀ (g : K → LocalPerm) (z : K → Vec),
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) → ∀ n : ℕ, ∀ x y : ℝ,
      (∀ l : ℕ+, n ≤ orderAt l v → sweepDeficit A Q l g z = x) →
      (∀ l : ℕ+, n ≤ orderAt l v → sweepDeficit B Q l g z = y) → x = y) :
    ProductRanks A v B := by
  classical
  intro J _ m I _ p n _
  obtain ⟨a,b,ha,u,hb,away⟩ := separate_places v n
  obtain ⟨j,depth⟩ := ((grow_at v).eventually (eventually_ge_atTop n)).exists
  let q := withScalars p a b
  let l := denominator j
  let add (m : J → Mark) := ((m ⊕ᵥ fun _ : I => ((0,0) : Mark)) ⊕ᵥ
    fun _ : I => ((0,0) : Mark))
  have eq (m : J → Mark) (nz : ∀ i, (m i).2 ≠ 0) :
      modularRank A q l (markedBox A (add m)) = modularRank B q l (markedBox B (add m)) := by
    have h : signedLoss A q l (add m) = signedLoss B q l (add m) := by
      apply (signed_quadrant A q l (add m)).segments (signed_quadrant B q l (add m))
      intro c e hc he
      obtain ⟨X,R,_,_,Q,g,z,o,w,t,r⟩ :=
        sparse_segment v p l m ha u hb away hs gen depth hc he nz
      exact same Q o w g z t n _ _ (r A) (r B)
    have e := congrFun (congrFun h 1) 1
    rw [unit_corner,unit_corner] at e
    exact sub_right_injective e
  have e : modularRank A q l (withSpaces A I (markedBox A m)) =
      modularRank B q l (withSpaces B I (markedBox B m)) := by
    have aux (C : AdelicModel F) :
        Tendsto (fun t : ℝ => modularRank C q l (markedBox C
          (add (fun i => ((m i).1,if (m i).2 = 0 then t else (m i).2)))))
          (𝓝[<] 0) (𝓝 (modularRank C q l (withSpaces C I (markedBox C m)))) := by
      have free : markedBox C (add m) = withSpaces C I (markedBox C m) := by
        simp only [add,marked_sum,marked_free,withSpaces]
      rw [← free]
      apply (marked_limit C q l (add m)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have le : t ≤ (0:ℝ) := le_of_lt ht
      unfold markedBox
      congr 2
      funext i
      rcases i with (i|i)|i
      · rfl
      · simp [add,mark,C.filtration_zero,RealFiltration.step_zero,le]
      · simp [add,mark,C.filtration_zero,RealFiltration.step_zero,le]
    apply tendsto_nhds_unique ((aux A).congr' ?_) (aux B)
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply eq
    intro i
    dsimp only
    split
    · exact (show t < 0 from ht).ne
    assumption
  have h := isolated_length A v p l (markedBox A m) ha u hb away depth
  rw [e] at h
  have r := h.symm.trans (isolated_length B v p l (markedBox B m) ha u hb away depth)
  exact sub_right_injective (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
    (mul_left_cancel₀ v.normalizedLogNorm_pos.ne' r))

end HeightGeometry.Tower
