import Multiplicity
import New.Foundations.Place.Pairing

/-!
# The depth of an intersection

The Busemann pairing of two indicators, with integer depth on the
right, gives the exact intersection length at that depth. The excess
over the global inner product is the index of addition on the two
subspaces. This identifies the two sources of multiplicities.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice Matrix PlaceModule
  CatZeroCone CatZeroCone.Ultralimit RealFiltration Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace Multiplicity

variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι : Type} [Fintype ι] {P : PlaceModule R} {M : RankModule K}
  (L : P.IntegralStructure O M) (S T : M.Sub ι)

/-- Length of the common reduction at depth m. -/
def overlap (m : ℕ) : ℝ :=
  val (L.lattice S m ⊓ L.lattice T m) - val (P.ball m ι)

section Index

variable [DecidableEq ι]

private theorem map_sum {D : Type} [CommRing D] {N : RankModule D} (A B : N.Sub ι) :
    (A.directSum B).map ((1 : Matrix ι ι D).fromCols 1) = A ⊔ B := by
  simpa using Sub.map_directSum_mul_fromCols A (1 : Matrix ι ι D) (1 : Matrix ι ι D) B 1

/-- The common reduction exceeds the reduction of the intersection
by exactly the truncated index of addition. -/
theorem overlap_index (m : ℕ) :
    overlap L S T m = m * dim (S ⊓ T) +
      L.truncatedIndex ((1 : Matrix ι ι O).fromCols 1) (S.directSum T) m := by
  let t := (1 : Matrix ι ι O).fromCols (1 : Matrix ι ι O)
  by_cases hm : m = 0
  · subst m
    have ez (U : M.Sub ι) : L.lattice U 0 = P.ball 0 ι :=
      le_antisymm ((L.isRay U).mem_Icc 0).2 ((L.isRay U).mem_Icc 0).1
    simp [overlap,ez,at_zero]
  have : NeZero m := ⟨hm⟩
  have base : (S.directSum T).map (t.mapAlgebraMap K) = S ⊔ T := by
    simp [t, Matrix.fromCols_map,map_sum]
  have image : (L.lattice (S.directSum T) m).mapSup (t.mapAlgebraMap R) (P.ball m ι) =
      L.lattice S m ⊔ L.lattice T m := by
    have he : (((L.reduction m).app (S.directSum T)).map t).1 =
        (L.lattice (S.directSum T) m).mapSup (t.mapAlgebraMap R) (P.ball m ι) :=
      L.coe_map_reductionAlong (σ := .id O) m rfl ..
    rw [← he, (L.reduction m).isLax.map_directSum]
    unfold t
    rw [map_sum]
    exact Subquotient.coe_mapSup (by simp)
  change overlap L S T m = m * dim (S ⊓ T) + L.truncatedIndex t _ m
  rw [overlap, IntegralStructure.truncatedIndex, image, base, L.val_lattice, val_ball,
    Int.cast_natCast]
  have h := val_sup_add_val_inf (L.lattice S m) (L.lattice T m)
  rw [L.val_lattice,L.val_lattice] at h
  have mod : dim (S ⊔ T) + dim (S ⊓ T) = dim S + dim T := val_sup_add_val_inf S T
  linarith [congrArg ((m : ℝ) * ·) mod]

end Index

section Layers

/-- In a modular lattice the gain of an intersection in the interval
[D,E] depends only on the images in that interval. -/
private theorem gain_in_interval {A : Type*} [Lattice A] [ValuedLattice A]
    [IsModularLattice A] (S T D E : A) (de : D ≤ E) :
    val (S ⊓ (D ⊔ T ⊓ E)) - val (S ⊓ D) =
      val ((E ⊓ (S ⊔ D)) ⊓ (E ⊓ (T ⊔ D))) - val D := by
  let Z := D ⊔ T ⊓ E
  have dz : D ≤ Z := le_sup_left
  have ze : Z ≤ E := sup_le de inf_le_right
  have id : E ⊓ (T ⊔ D) = Z := by
    rw [← inf_sup_assoc_of_le _ de, sup_comm, inf_comm]
  have eq : (E ⊓ (S ⊔ D)) ⊓ Z = S ⊓ Z ⊔ D := by
    rw [inf_comm _ Z, ← inf_assoc, inf_of_le_left ze, ← inf_sup_assoc_of_le _ dz,
      inf_comm Z S]
  rw [id, eq]
  have h := val_sup_add_val_inf (S ⊓ Z) D
  rw [inf_assoc, inf_of_le_right dz] at h
  change val (S ⊓ Z) - _ = _
  linarith

/-- The length of an intersection in any block of m successive
layers at offset s is independent of s. -/
private theorem common_layers (m s n : ℕ) (le : s + m ≤ n) :
    val (L.lattice S n ⊓ (P.ball (s + m : ℕ) ι ⊔ L.lattice T n ⊓ P.ball s ι)) -
      val (L.lattice S n ⊓ P.ball (s + m : ℕ) ι) = overlap L S T m := by
  rw [gain_in_interval _ _ _ _ (ball_antitone (by omega))]
  have translate (U : M.Sub ι) :
      (P.twist (-(s : ℤ))).app (P.ball s ι ⊓ (L.lattice U n ⊔ P.ball (s + m : ℕ) ι)) =
        L.lattice U m := by
    rw [ValuedModule.Hom.app_inf, twist_ball, neg_add_cancel, ← layer_eq,
      (L.isRay U).layer_eq le]
  unfold overlap
  rw [← translate S, ← translate T, ← ValuedModule.Hom.app_inf, val_twist,
    val_ball,val_ball]
  push_cast
  ring

end Layers

section Steps

variable {A : Type*} [CompleteMetricLattice A] (u : RealFiltration A)
    (ceil : ∀ a : ℝ, u.step ⌈a⌉ = u.step a)
include ceil

/-- A single step raises the part in T by m jumps. -/
private theorem raise_step (T : A) (m : ℕ) (a : ℝ) :
    (u ∔ (m : ℝ≥0) • indicator T).step a =
      u.step a ⊔ T ⊓ u.step (a - m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have ne : (m : ℝ≥0) ≠ 0 := by positivity
  let v := (m : ℝ≥0) • indicator T
  have step (b : ℝ) :
      v.step b = if b ≤ 0 then ⊤ else if b ≤ (m : ℝ) then T else ⊥ := by
    simp only [v, step_smul ne, NNReal.coe_natCast, step_indicator, div_le_iff₀ pos,
      zero_mul, one_mul]
  have bounded : v ≤ RealFiltration.const m := by
    intro b
    rw [step b, step_const]
    split_ifs <;> first | exact le_top | exact bot_le | exfalso; linarith
  have first : (u ∔ v).step a ≤ u.step a ⊔ T := by
    obtain ⟨b,hb,ba⟩ := exists_between (show (⌈a⌉ : ℝ) - 1 < a by
      linarith [Int.ceil_lt_add_one a])
    have e : ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.mpr ⟨hb,ba.le.trans (Int.le_ceil _)⟩
    have eq : u.step b = u.step a := by rw [← ceil b,e,ceil]
    refine step_coneAdd_le (a := b) (b := a - b) (eq.trans_le le_sup_left) ?_ (by linarith)
    rw [step,ite_eq_right (not_le.mpr (sub_pos.mpr ba))]
    split <;> first | exact le_sup_right | exact bot_le
  have second : (u ∔ v).step a ≤ u.step (a - m) := by
    simpa only [coneAdd_const,step_shift] using
      (RealFiltration.coneAdd_mono (le_refl u) bounded) a
  apply le_antisymm
  · rw [← sup_inf_assoc_of_le T (u.antitone_step (sub_le_self a pos.le))]
    exact le_inf first second
  refine sup_le ?_ ?_
  · simpa [step] using step_inf_step_le_step_coneAdd u v a 0
  simpa [step,not_le.mpr pos, inf_comm] using
    step_inf_step_le_step_coneAdd u v (a - m) m

private theorem raise_ceil (T : A) (m : ℕ) (a : ℝ) :
    (u ∔ (m : ℝ≥0) • indicator T).step ⌈a⌉ = (u ∔ (m : ℝ≥0) • indicator T).step a := by
  rw [raise_step u ceil, raise_step u ceil, ceil, ← ceil (a - m),Int.ceil_sub_natCast]
  push_cast
  rfl

end Steps

section Quotients

variable (n : ℕ) [NeZero n]

private theorem meet_coe (A B : (P.adicQuotient O n).Sub ι) :
    (A ⊓ B).1 = A.1 ⊓ B.1 := Subquotient.coe_infComap (by simp)

private theorem join_coe (A B : (P.adicQuotient O n).Sub ι) :
    (A ⊔ B).1 = A.1 ⊔ B.1 := Subquotient.coe_mapSup (by simp)

/-- The common length in a single finite quotient. -/
theorem overlap_reduction :
    (n : ℝ) * ⟪indicator ((L.reduction n).app S), indicator ((L.reduction n).app T)⟫ =
      overlap L S T n := by
  rw [inner_indicator_indicator, overlap]
  have h := Subquotient.val_coe ((L.reduction n).app S ⊓ (L.reduction n).app T)
  erw [meet_coe n ((L.reduction n).app S) ((L.reduction n).app T)] at h
  exact (eq_sub_of_add_eq h.symm)

local notation "Ξ" => P.adicFiltration O ι n

private theorem adic_ceil (a : ℝ) : (Ξ).step ⌈a⌉ = (Ξ).step a :=
  Subtype.ext (by simp [coe_step_adicFiltration])

/-- The j-th summand of the pairing at level n is the intersection
in a block. Blocks at the two ends can be shorter than m. -/
private theorem block (m j : ℕ) :
    let W := Ξ ∔ (m : ℝ≥0) • indicator ((L.reduction n).app T)
    let A := (L.reduction n).app S
    val (A ⊓ W.step (m - j)) - val (A ⊓ (Ξ).step (m - j)) =
      overlap L S T (n - (j - m) - (n - j)) / n := by
  have a : ((Ξ).step ((m : ℝ) - j)).1 = P.ball (n - (j - m) : ℕ) ι := by
    rw [coe_step_adicFiltration,Int.ceil_sub_natCast, Int.ceil_natCast]
    congr 2
    omega
  have b : ((Ξ).step ((m : ℝ) - j - m)).1 = P.ball (n - j : ℕ) ι := by
    simp [coe_step_adicFiltration,Int.ceil_neg]
  let s := n - j
  let l := n - (j - m) - s
  have bound : s + l ≤ n := by unfold l s; omega
  have h := common_layers L S T l s n bound
  rw [show s + l = n - (j - m) by unfold l s; omega] at h
  dsimp only
  have renorm (A B : (P.adicQuotient O n).Sub ι) :
      val A - val B = (val A.1 - val B.1) / n := Subquotient.val_sub A B
  rw [raise_step Ξ (adic_ceil n), renorm]
  erw [meet_coe (O := O) (P := P) n, meet_coe (O := O) (P := P) n,
    join_coe (O := O) (P := P) n, meet_coe (O := O) (P := P) n,a,b]
  exact congrArg (· / (n : ℝ)) h

/-- The finite-level pairing is a sum of common lengths. -/
private theorem level_sum (m : ℕ) :
    let W := Ξ ∔ (m : ℝ≥0) • indicator ((L.reduction n).app T)
    let A := (L.reduction n).app S
    ⟪indicator A, W⟫ - ⟪indicator A, Ξ⟫ =
      (∑ j ∈ range (m + n), overlap L S T (n - (j - m) - (n - j))) / n := by
  have low : Ξ ∈ Set.Icc (RealFiltration.const (-(n : ℝ)))
      (RealFiltration.const (0 : ℕ)) := ofInt_mem_Icc ..
  have bot (a : ℝ) (h : 0 < a) : (Ξ).step a = ⊥ :=
    le_const_iff.mp low.2 a (by simpa using h)
  have bd : Ξ ∈ Set.Icc (RealFiltration.const (-(n : ℝ))) (RealFiltration.const (m : ℕ)) :=
    ⟨low.1, le_const_iff.mpr fun a ha => bot a ((Nat.cast_nonneg m).trans_lt ha)⟩
  have hi : Ξ ∔ (m : ℝ≥0) • indicator ((L.reduction n).app T) ∈
      Set.Icc (RealFiltration.const (-(n : ℝ))) (RealFiltration.const (m : ℕ)) := by
    constructor
    · intro a
      rw [raise_step Ξ (adic_ceil n)]
      exact (low.1 a).trans le_sup_left
    refine le_const_iff.mpr fun a ha => ?_
    rw [raise_step Ξ (adic_ceil n), bot a ((Nat.cast_nonneg m).trans_lt ha),
      bot _ (sub_pos.mpr ha), inf_bot_eq, sup_bot_eq]
  dsimp only
  rw [inner_indicator_eq_sum (raise_ceil Ξ (adic_ceil n) _ m) hi,
    inner_indicator_eq_sum (adic_ceil n) bd, sub_sub_sub_cancel_right, ← sum_sub_distrib,
    Finset.sum_div]
  exact sum_congr rfl fun j _ => block L S T n m j

/-- For n at least m the effect of the two ends is a constant
divided by n. This equality precedes the ultralimit. -/
theorem finite_pairing (m : ℕ) (hm : m ≤ n) :
    let W := Ξ ∔ (m : ℝ≥0) • indicator ((L.reduction n).app T)
    let A := (L.reduction n).app S
    ⟪indicator A, W⟫ - ⟪indicator A, Ξ⟫ = overlap L S T m +
      ((∑ j ∈ range m, (overlap L S T j + overlap L S T (m - j))) -
        m * overlap L S T m) / n := by
  refine (level_sum L S T n m).trans ?_
  let f (j : ℕ) := overlap L S T (n - (j - m) - (n - j))
  have split : ∑ j ∈ range (m + n), f j =
      (∑ j ∈ range m, overlap L S T j) + ((n - m : ℕ) * overlap L S T m +
        ∑ j ∈ range m, overlap L S T (m - j)) := by
    rw [sum_range_add]
    congr 1
    · exact sum_congr rfl fun j hj => by
        unfold f
        rw [show n - (j - m) - (n - j) = j by have := mem_range.mp hj; omega]
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hm]
    rw [sum_range_add]
    congr 1
    · simpa only [sum_const,card_range,nsmul_eq_mul] using sum_congr
        (rfl : range (n - m) = _) (f := fun j => f (m + j))
        (g := fun _ => overlap L S T m) fun j hj => by
          unfold f
          congr 1
          have := mem_range.mp hj
          omega
    exact sum_congr rfl fun j hj => by
      unfold f
      congr 1
      have := mem_range.mp hj
      omega
  rw [split, sum_add_distrib, Nat.cast_sub hm]
  have pos : (n : ℝ) ≠ 0 := NeZero.ne _
  field_simp
  ring

end Quotients

/-- The local pairing at integer depth m already occurs in the
single quotient of thickness m. -/
theorem pair_overlap (m : ℕ) :
    L.pairing.pair (indicator S) ((m : ℝ≥0) • indicator T) = overlap L S T m := by
  let E := (∑ j ∈ range m, (overlap L S T j + overlap L S T (m - j))) -
    m * overlap L S T m
  have vanish := (tendsto_natCast_atTop_atTop.comp
    PNat.tendsto_hyperfilter_atTop).const_div_atTop E
  have lim := vanish.const_add (overlap L S T m)
  rw [add_zero] at lim
  refine tendsto_nhds_unique (FiltrationPairing.tendsto_ofTower _ _
    (fun n : ℕ+ => (L.reduction n).subspaceHom) (fun n : ℕ+ => P.adicFiltration O ι n))
    (lim.congr' ?_)
  filter_upwards [PNat.tendsto_hyperfilter_atTop.eventually (eventually_ge_atTop m)] with n hn
  simp only [RealFiltration.map_smul, RealFiltration.map_indicator]
  exact (finite_pairing L S T n m hn).symm

/-- The local contact of two indicators is precisely a truncated
index. In particular it is symmetric in S and T. -/
theorem pair_index [DecidableEq ι] (m : ℕ) :
    L.pairing.pair (indicator S) ((m : ℝ≥0) • indicator T) -
      ⟪indicator S,(m : ℝ≥0) • indicator T⟫ =
      L.truncatedIndex ((1 : Matrix ι ι O).fromCols 1) (S.directSum T) m := by
  rw [pair_overlap, overlap_index, CatZeroCone.inner_smul_right, inner_indicator_indicator,
    NNReal.coe_natCast]
  exact add_sub_cancel_left _ _

section Limit

variable (U V : ℕ → M.Sub ι)
  {q : ℕ → ℝ≥0} (hq : ∀ k, 0 < q k)

/-- Arbitrary sequences of indicators in a fixed arity are bounded. -/
theorem represents_indicators :
    Represents (fun k => indicator (U k)) (ofFamily (hyperfilter ℕ) (fun k => indicator (U k))) := by
  refine ⟨isBoundedUnder_of_eventually_le (a := Real.sqrt (val (⊤ : M.Sub ι)))
    (.of_forall fun k => ?_),rfl⟩
  rw [← Real.sqrt_sq (CatZeroCone.norm_nonneg (indicator (U k))),
    ← CatZeroCone.inner_self, inner_indicator_indicator, inf_idem]
  exact Real.sqrt_le_sqrt (val_mono le_top)

theorem variable_depth {Z : Type*} [CatZeroCone Z]
    {f : ℕ → Z} {y : Ultrapower Z} (hy : Represents f y)
    {r : ℕ → ℝ≥0} {t : ℝ≥0} (lim : Tendsto r (hyperfilter ℕ) (𝓝 t)) :
    Represents (fun k => r k • f k) (t • y) := by
  have h := (tendsto_iff_dist_tendsto_zero.mp lim).mul hy.tendsto_norm
  rw [zero_mul] at h
  refine (hy.smul t).congr_dist (.of_forall fun k => ?_) h
  simpa only [dist_comm t, CatZeroCone.norm_def] using dist_pair_smul t (r k) (f k)

local notation "u" => ofFamily (hyperfilter ℕ) (fun k => indicator (U k))
local notation "w" => ofFamily (hyperfilter ℕ) (fun k => indicator (V k))
variable [DecidableEq ι]
local notation "π₊" => Matrix.fromCols (1 : Matrix ι ι O) (1 : Matrix ι ι O)

include hq

/-- The excess of the local pairing is the limit of the actual
truncated indices. Any sequence of integral depths with the right
asymptotic ratio gives the same limit. -/
theorem index_limit (m : ℕ → ℕ) {r : ℝ≥0}
    (lim : Tendsto (fun k => (m k : ℝ≥0) / q k) (hyperfilter ℕ) (𝓝 r)) :
    Tendsto (fun k => L.truncatedIndex π₊ ((U k).directSum (V k)) (m k) / q k)
      (hyperfilter ℕ) (𝓝 (((L.pairing.atScales hq).pair u (r • w)) - ⟪u,r • w⟫)) := by
  have hv := variable_depth (represents_indicators V) lim
  have hs := represents_indicators U
  refine ((L.pairing.tendsto_atScales hq hs hv).sub (hs.tendsto_inner hv)).congr fun k => ?_
  rw [← pair_index, smul_smul, mul_div_cancel₀ _ (hq k).ne',
    sub_div, CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right, NNReal.coe_div,
    div_mul_eq_mul_div]

theorem rounded_depth (large : Tendsto q (hyperfilter ℕ) atTop) (r : ℝ≥0) :
    Tendsto (fun k => (⌊r * q k⌋₊ : ℝ≥0) / q k) (hyperfilter ℕ) (𝓝 r) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (NNReal.tendsto_coe_atTop.mpr large).const_div_atTop 1
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h
  have low := Nat.floor_le (zero_le : 0 ≤ r * q k)
  have hi := Nat.lt_floor_add_one (r * q k)
  have le : (⌊r * q k⌋₊ : ℝ≥0) / q k ≤ r := (div_le_iff₀ (hq k)).mpr low
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr le)),
    NNReal.coe_div, neg_sub, sub_le_comm, sub_le_iff_le_add, ← add_div,
    le_div_iff₀ (NNReal.coe_pos.mpr (hq k))]
  simpa [add_comm] using NNReal.coe_le_coe.mpr hi.le

/-- Real depths use the same discrete distributions. The total
mass at a given stage is bounded by the ambient rank. -/
theorem multiplicity_limit (large : Tendsto q (hyperfilter ℕ) atTop)
    (finite : ∀ k, L.HasFiniteIndex π₊ ((U k).directSum (V k))) (r : ℝ≥0) :
    Tendsto (fun k => (∑' i : ℕ, (↑(min (i + 1) ⌊r * q k⌋₊) : ℝ) *
      multiplicity L π₊ ((U k).directSum (V k)) i) / q k)
      (hyperfilter ℕ) (𝓝 (((L.pairing.atScales hq).pair u (r • w)) - ⟪u,r • w⟫)) := by
  refine (index_limit L U V hq _ (rounded_depth hq large r)).congr fun k => ?_
  rw [(hasSum_clipped _ _ _ (finite k) _).tsum_eq]

end Limit

end Multiplicity
