import PrimeRows

/-!
# A separation inside the regular component

Regularity alone does not suffice for recovery from a fixed
prime. Two constants of degree zero agree at that prime on
all probes, even when the height of the probes is unrestricted.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

open HeightGeometry

theorem height_constant_iff (z : A) :
    const z ∈ heightClosure A ↔ z ∈ closure {u : A | ∃ b, HeightLE u b} := by
  have closed : IsClosed (heightClosure A) := isClosed_closure
  have lim := height_fibre_distance (constant_mem z)
  simp_rw [fibre_const] at lim
  rw [← closed.closure_eq,mem_closure_iff_infDist_zero (heightClosure_nonempty A),
    mem_closure_iff_infDist_zero (show {u : A | ∃ b, HeightLE u b}.Nonempty from
      ⟨0,0,heightLE_zero⟩),tendsto_nhds_unique lim tendsto_const_nhds]

/-- The singular component cannot account for the failure at
a fixed prime. The two examples have zero singular component. -/
theorem prime_row_boundary (A : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x y : A, HeightLE x 0 ∧ boundedPart x = x ∧ boundedPart y = y ∧
      const x ∈ heightClosure A ∧ const y ∈ hnClosure A ∧ const y ∉ heightClosure A ∧
      (const x).DegreeLE 0 ∧ (const y).DegreeLE 0 ∧
      0 < dist (const x) (const y) ∧
      (∀ r : ℝ≥0, v.pairing.SamePairing (r • y) (r • x)) ∧
      ∀ u : A, v.pairing.pair y u = v.pairing.pair x u := by
  obtain ⟨x,y,hx,col,row,_,pos,far⟩ := separated A v
  have bx := height_fixed hx
  have by' : boundedPart y = y := by
    have one : v.pairing.pair x y = v.pairing.pair x (boundedPart y) :=
      (local_pairing_projection (A.lattices v).pairing NNReal.factorial_pos y x bx).1
    have two : v.pairing.pair y (boundedPart y) =
        v.pairing.pair (boundedPart y) (boundedPart y) :=
      (local_pairing_projection (A.lattices v).pairing NNReal.factorial_pos y _ (boundedPart_fixed y)).2
    have eq := (row y).trans (one.trans ((row (boundedPart y)).symm.trans two))
    rw [BusemannPairing.pair_self,BusemannPairing.pair_self,one_mul,one_mul] at eq
    have zero : singularPart y = 0 :=
      CatZeroCone.norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [parts_norm y,eq]))
    simpa only [zero,coneAdd_zero] using (parts_sum y).symm
  have outside : y ∉ closure {u : A | ∃ b, HeightLE u b} := by
    intro mem
    obtain ⟨u,⟨b,hb⟩,near⟩ := mem_closure_iff.mp mem (‖y‖/2) (by positivity)
    linarith only [near,far u b hb]
  have good : const x ∈ heightClosure A :=
    (height_constant_iff x).mpr (subset_closure ⟨0,hx⟩)
  have bad := mt (height_constant_iff y).mp outside
  refine ⟨x,y,hx,bx,by',good,constant_mem y,bad,degreeLE_const x,degreeLE_const y,
    dist_pos.mpr ?_,col,row⟩
  exact fun eq => bad (eq ▸ good)

end JetGeometry
