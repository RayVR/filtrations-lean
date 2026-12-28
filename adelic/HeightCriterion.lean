import HeightCone

/-!
# Which marked filtrations come from finite heights?

The arithmetic test is the large-slope limit of the height
envelopes on the fibres. It need only vanish on an infinite
set. The resulting closed set is stable under cone addition.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

theorem height_criterion (member : Ω ∈ hnClosure A) :
    Ω ∈ heightClosure A ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ s in cofinite, ∃ u : A,
      (∃ b, HeightLE u b) ∧ dist (Ω.fibre s) u < ε := by
  have lim := height_fibre_distance member
  let D := {u : A | ∃ b, HeightLE u b}
  have ne : D.Nonempty := ⟨0,0,heightLE_zero⟩
  have closed : IsClosed (heightClosure A) := isClosed_closure
  rw [← closed.closure_eq,mem_closure_iff_infDist_zero (heightClosure_nonempty A)]
  constructor
  · intro eq ε pos
    rw [eq] at lim
    exact (lim.eventually_lt_const pos).frequently.mono fun s hs => (infDist_lt_iff ne).mp hs
  intro h
  refine le_antisymm (le_of_forall_pos_le_add ?_) infDist_nonneg
  intro ε pos
  rw [zero_add]
  exact le_of_tendsto_of_frequently lim ((h ε pos).mono fun s hs =>
    ((infDist_lt_iff ne).mpr hs).le)

theorem height_of_fibres (member : Ω ∈ hnClosure A)
    (often : ∃ᶠ s in cofinite, Ω.fibre s ∈ closure {u : A | ∃ b, HeightLE u b}) :
    Ω ∈ heightClosure A :=
  (height_criterion member).mpr fun ε pos => often.mono fun _ h => mem_closure_iff.mp h ε pos

/-- Full norm is used in the hypothesis that gives the public
linear curve. It is unnecessary for the heights of the digits. -/
theorem jet_height {a c : I → DigitProfile} {V : SampleSpace → I ⊕ I → 𝓞 F}
    (curve : IsJetCurve a c V Ω) : Ω ∈ heightClosure A := by
  let u : ℕ ↪ OnePoint F := ⟨fun n => ((n : 𝓞 F) : F),
    OnePoint.coe_injective.comp (RingOfIntegers.coe_injective.comp Nat.cast_injective)⟩
  refine height_of_fibres (jet_reconstruction curve u).1
    ((Set.infinite_range_of_injective u.injective).frequently_cofinite.mono ?_)
  rintro _ ⟨n,rfl⟩
  change Ω.fibre ((n : 𝓞 F) : F) ∈ _
  rw [curve.fibre_eq]
  exact digit_height_closure A _ _

theorem closure_regular (h : Ω ∈ heightClosure A) : boundedPart Ω = Ω := by
  refine closure_minimal (t := {z : LimitBundleFiltration A | boundedPart z = z}) ?_
    (isClosed_eq continuous_boundedPart continuous_id) h
  rintro _ ⟨J,f,ν,z,c,hz,rfl⟩
  change boundedPart (c • hnFiltration ν z) = _
  rw [boundedPart_smul,fixed_hn ν (fun j => closure_fixed (subset_closure (hz j)))]

/-- A norm-preserving contraction respects a sum up to the loss
in squared distance of the two summands. -/
theorem sum_fibre_loss (Ω Ψ : LimitBundleFiltration A) (s : OnePoint F) :
    dist ((Ω ∔ Ψ).fibre s) (Ω.fibre s ∔ Ψ.fibre s)^2 ≤
      dist Ω Ψ ^ 2 - dist (Ω.fibre s) (Ψ.fibre s) ^ 2 := by
  let a := Ω ∔ Ψ
  have h₁ := pow_le_pow_left₀ dist_nonneg (dist_fibre_le a Ω s) 2
  have h₂ := pow_le_pow_left₀ dist_nonneg (dist_fibre_le Ψ a s) 2
  have left : dist a Ω = ‖Ψ‖ := by rw [show a = Ψ ∔ Ω from coneAdd_comm ..,dist_coneAdd_self]
  have right : dist Ψ a = ‖Ω‖ := by rw [dist_comm]; exact dist_coneAdd_self ..
  rw [left] at h₁
  rw [right] at h₂
  rw [dist_sq_eq,norm_fibre,norm_fibre] at h₂
  refine (dist_coneAdd_sq_le ..).trans ?_
  rw [norm_fibre,dist_sq_eq Ω Ψ,dist_sq_eq (Ω.fibre s),norm_fibre,norm_fibre,
    CatZeroCone.inner_comm (Ω.fibre s)]
  unfold a at h₁ h₂
  rw [norm_coneAdd_sq] at h₂
  linarith only [h₁,h₂]

theorem height_subcone (A : FiltrationCone F) : IsSubcone (heightClosure A) := by
  have scale (r : ℝ≥0) (x) (mem : x ∈ heightClosure A) : r • x ∈ heightClosure A := by
    refine map_mem_closure (f := fun p : LimitBundleFiltration A => r • p) (by fun_prop) mem ?_
    rintro _ ⟨J,f,ν,z,c,hz,rfl⟩
    exact ⟨J,f,ν,z,r*c,hz,smul_smul ..⟩
  obtain ⟨x,hx⟩ := heightClosure_nonempty A
  refine ⟨isClosed_closure,by simpa using scale 0 _ hx,scale,?_⟩
  have closed : IsClosed (heightClosure A) := isClosed_closure
  intro p hp q hq
  refine closed.closure_subset (map_mem_closure₂ (f := (· ∔ ·)) (by fun_prop) hp hq ?_)
  rintro _ ⟨J,f,ν,z,c,hz,rfl⟩ _ ⟨K,g,μ,y,d,hy,rfl⟩
  let u := c • hnFiltration ν z
  let v := d • hnFiltration μ y
  have a : u ∈ hnClosure A := subset_closure ⟨_,f,ν,z,c,rfl⟩
  have b : v ∈ hnClosure A := subset_closure ⟨_,g,μ,y,d,rfl⟩
  have lim := closure_distance (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) a b
  refine (height_criterion ((adelic_subcone A).coneAdd_mem _ a _ b)).mpr fun ε pos => ?_
  have small := (tendsto_const_nhds (x := dist u v ^ 2)).sub (lim.pow 2)
  rw [sub_self] at small
  apply Eventually.frequently
  filter_upwards [(Set.finite_range ν).eventually_cofinite_notMem,
    (Set.finite_range μ).eventually_cofinite_notMem,small.eventually_lt_const (pow_pos pos 2)]
    with s ou ov hs
  refine ⟨_,?_,lt_of_pow_lt_pow_left₀ 2 pos.le ((sum_fibre_loss u v s).trans_lt hs)⟩
  obtain ⟨m,hm⟩ := height_smul_finite (finite_height_fibre ou hz) c
  obtain ⟨n,hn⟩ := height_smul_finite (finite_height_fibre ov hy) d
  unfold u v
  rw [fibre_smul,fibre_smul]
  exact ⟨m+n,by simpa only [zero_add] using hm.coneAdd hn⟩

end JetGeometry
