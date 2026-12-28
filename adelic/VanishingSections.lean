import New.ModP.ParabolicBundle.Reduction

/-!
# Removing a prescribed number of zero coefficients

Vanishing of the first d jets imposes a factor of degree d.
Division by the local parameter preserves membership in the
subbundle and preserves the dimension of the section space.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

/-- Bound the dimension after removing d initial jets. -/
theorem dim_after_zeros (x : Subbundle M) (s : OnePoint K) (e d : ℕ)
    (L : M.Sub (Fin (e+d))) (le : L ≤ x.sections (e+d))
    (zero : ∀ z ∈ L, ∀ j < d, moduleJet s z j = 0) :
    dim L ≤ dim (x.sections e) := by
  induction d with
  | zero => exact dim_mono le
  | succ d ih =>
    have ker : L.infKer (jetRow s (e+d+1) 0) = L := by
      ext z
      rw [Sub.mem_infKer]
      exact and_iff_left_of_imp fun hz => funext fun _ => zero z hz 0 (Nat.succ_pos _)
    have eq : dim L = dim (L.comap (mulLocalParameter s (e+d))) := by
      exact (congrArg dim (ker.symm.trans
        (infKer_jetRow_zero_eq_map_comap (e := e+d) s L))).trans (dim_map_localParameter ..)
    rw [eq]
    refine ih _ ?_ ?_
    · rw [← x.isSaturatedAt_sections s (e+d)]
      exact Sub.comap_mono _ le
    intro z hz j hj
    rw [← (moduleJet_mul_localParameter s z).2]
    exact zero _ (Sub.mem_comap.mp hz) _ (Nat.succ_lt_succ hj)

/-- Sections supported on the upper half of the coefficients
have the first half of their jets zero at zero. -/
theorem dim_high_half {x : Subbundle M} {e : ℕ} {L : M.Sub (Fin (e+e))}
    (le : L ≤ x.sections (e+e)) (zero : ∀ z ∈ L, ∀ i : Fin (e+e), i.val < e → z i = 0) :
    dim L ≤ dim (x.sections e) := by
  apply dim_after_zeros x (0 : K) e e L le
  intro z hz j hj
  let i : Fin (e+e) := ⟨j,by omega⟩
  change (jetMatrix (.some (0 : K)) _).onTuples z i = 0
  rw [jetMatrix_zero,onTuples_one]
  exact zero z hz i hj

/-- Sections supported on the lower half of the coefficients
have the first half of their jets zero at infinity. -/
theorem dim_low_half {x : Subbundle M} {e : ℕ} {L : M.Sub (Fin (e+e))}
    (le : L ≤ x.sections (e+e)) (zero : ∀ z ∈ L, ∀ i : Fin (e+e), e ≤ i.val → z i = 0) :
    dim L ≤ dim (x.sections e) := by
  apply dim_after_zeros x .infty e e L le
  intro z hz j hj
  let i : Fin (e+e) := ⟨j,by omega⟩
  change (jetMatrix (.infty : OnePoint K) _).onTuples z i = 0
  have hi : e ≤ i.rev.val := by simp [Fin.val_rev,i]; omega
  simpa [onTuples_apply,jetMatrix_infty_apply,ite_smul] using zero z hz i.rev hi

end JetGeometry
