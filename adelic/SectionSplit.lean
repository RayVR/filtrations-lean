import VanishingSections

/-!
# Splitting sections between two integral charts

Multiply coefficient i by c^min(i,e) before reduction. On the
new space, multiplication by c^(e-i) for i below e and by one
elsewhere recovers the original sections up to a common scale.
Modulo the prime this retains just the high coefficients.

The kernel of this projection consists of low coefficients.
Multiplication by c^(i-e) for i above e and by one elsewhere
embeds the kernel into the reduction of the sections after
substitution T ↦ cT. Rank–nullity pays for both charts at once.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k]
  {M : RankModule K} {N : RankModule k} {σ : O →+* k}
  (r : M.Reduction σ N) {e : ℕ} {c : O}

private theorem diag_apply {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module R V] (d : ι → R) (z : ι → V) (i) :
    (diagonal d).onTuples z i = d i • z i := by
  simp [onTuples_apply,diagonal_apply,ite_smul]

private theorem dim_diag {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → K)
    (nz : ∀ i, d i ≠ 0) (L : M.Sub ι) : dim (L.map (diagonal d)) = dim L := by
  have ker : L.infKer (diagonal d) = ⊥ := by
    refine bot_unique fun z h => Sub.mem_bot.mpr (funext fun i => ?_)
    have eq := congrFun (Sub.mem_infKer.mp h).2 i
    simpa [diag_apply,nz] using eq
  rw [← dim_map_add_dim_infKer (diagonal d) L,ker,dim_bot,add_zero]

private theorem reduce_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) {L L' : M.Sub ι}
    (step : L.map (diagonal fun i => algebraMap O K c ^ d i) ≤ L') :
    (r.app L).map (diagonal fun i => σ c ^ d i) ≤ r.app L' := by
  have up : (diagonal fun i => c ^ d i).mapAlgebraMap K ∈ L.hom L' := by
    rw [Sub.mem_hom]
    simpa [mapAlgebraMap,diagonal_map] using Sub.map_le_iff_forall_onTuples_mem.mp step
  rw [Sub.map_le_iff_forall_onTuples_mem]
  simpa [diagonal_map] using Sub.mem_hom.mp (r.isLax.mem_hom _ up)

variable [Infinite k]

/-- The dimension in length 2e is bounded by the sum of the
dimensions in length e of the two special fibres. -/
theorem split_sections (nz : algebraMap O K c ≠ 0) (vanish : σ c = 0)
    (L : M.Sub (Fin (e+e))) {x y : Subbundle N}
    (orig : r.app L ≤ x.sections (e+e))
    (scaled : r.app (L.map (diagonal fun i => algebraMap O K c ^ i.val)) ≤ y.sections (e+e)) :
    dim L ≤ dim (x.sections e) + dim (y.sections e) := by
  let d (i : Fin (e+e)) := min i.val e
  let H := diagonal fun i : Fin (e+e) => σ c ^ (e - i.val)
  let B := diagonal fun i : Fin (e+e) => σ c ^ (i.val - e)
  let J := L.map (diagonal fun i => algebraMap O K c ^ d i)
  let S := r.app J
  have high : S.map H ≤ x.sections (e+e) := by
    refine le_trans (reduce_diag r (c := c) (L := J) (fun i : Fin (e+e) => e - i.val) ?_) orig
    unfold J
    have eq : (fun i : Fin (e+e) => algebraMap O K c ^ (e - i.val) *
        algebraMap O K c ^ d i) = (algebraMap O K c ^ e) • (fun _ => (1 : K)) := by
      funext i
      rw [← pow_add,show e - i.val + d i = e from by unfold d; omega]
      simp
    rw [Sub.map_map,diagonal_mul_diagonal,eq,diagonal_smul,diagonal_one,
      Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr (pow_ne_zero e nz)),Sub.map_one]
  have back : S.map B ≤ y.sections (e+e) := by
    refine le_trans (reduce_diag r (c := c) (L := J) (fun i : Fin (e+e) => i.val - e) ?_) scaled
    unfold J
    rw [Sub.map_map,diagonal_mul_diagonal]
    have eq (i : Fin (e+e)) : i.val - e + d i = i.val := by unfold d; omega
    simp only [← pow_add,eq,le_rfl]
  have off (z) (hz : z ∈ S.infKer H) (i : Fin (e+e)) (hi : e ≤ i.val) : z i = 0 := by
    have eq := congrFun (Sub.mem_infKer.mp hz).2 i
    simpa [H,diag_apply,Nat.sub_eq_zero_of_le hi] using eq
  have low : S.infKer H ≤ y.sections (e+e) := by
    apply le_trans _ back
    intro z hz
    refine Sub.mem_map.mpr ⟨z,(Sub.mem_infKer.mp hz).1,funext fun i => ?_⟩
    obtain h|h := le_total i.val e
    · simp [B,diag_apply,Nat.sub_eq_zero_of_le h]
    simp [B,diag_apply,off z hz i h]
  have rank : dim S = dim L := (r.dim_app J).trans (dim_diag _ (fun _ => pow_ne_zero _ nz) L)
  rw [← rank,← dim_map_add_dim_infKer H S]
  refine add_le_add (dim_high_half high ?_) (dim_low_half low off)
  intro z hz i hi
  obtain ⟨w,_,rfl⟩ := Sub.mem_map.mp hz
  simp [H,diag_apply,vanish,zero_pow (Nat.sub_pos_of_lt hi).ne']

end JetGeometry
