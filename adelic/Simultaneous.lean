import ShortSpan
import Denominators
import Growth
import Mathlib.RingTheory.Kaehler.Basic

/-!
# One evaluation for all relative differentials

The finite tests generate an ultrafilter on the ordinary space
of derivations. Evaluation in the resulting ultrapower separates
all relative one-forms. At each finite tuple the representing
derivations obey the integral and archimedean bounds on a set
in the ultrafilter. The set may depend on the tuple.

The target matters. An ordinary relative derivation with even
the integral bound on every tuple would vanish.
-/

noncomputable section

open Filter Topology Asymptotics NumberField Set Hyperrat Module

namespace ArithmeticLine

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι} {L : U.Scale}
local notation "K" => (Hyperrat L)
local notation "E" => (smallHeightField L)
local notation "Diff" => KaehlerDifferential E K
local notation "Vel" => Derivation E K K

/-- Every relative differential uses only a finite list of arguments.
Extra arguments can be included without changing the evaluation. -/
private theorem finite_support (ω : Diff) :
    ∃ s : Finset K, ∀ t : Finset K, s ⊆ t →
      ∃ f : (t → K) →ₗ[K] K, ∀ δ : Vel, δ.liftKaehlerDifferential ω = f (δ ∘ Subtype.val) := by
  classical
  have h : ω ∈ Submodule.span K (range (KaehlerDifferential.D E K)) :=
    by rw [KaehlerDifferential.span_range_derivation]; trivial
  induction h using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨x,rfl⟩ := h
    refine ⟨{x}, fun t ht => ⟨LinearMap.proj (⟨x,ht (by simp)⟩ : t),fun δ => ?_⟩⟩
    exact Derivation.liftKaehlerDifferential_comp_D _ _
  | zero => exact ⟨∅,fun _ _ => ⟨0,fun δ => by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨r,hr⟩ := hy
    refine ⟨s ∪ r,fun t ht => ?_⟩
    obtain ⟨f,hf⟩ := hs t (Finset.subset_union_left.trans ht)
    obtain ⟨g,hg⟩ := hr t (Finset.subset_union_right.trans ht)
    exact ⟨f+g,fun δ => by rw [map_add,hf,hg,LinearMap.add_apply]⟩
  | smul a x _ hx =>
    obtain ⟨s,hs⟩ := hx
    refine ⟨s,fun t ht => ?_⟩
    obtain ⟨f,hf⟩ := hs t ht
    exact ⟨a • f,fun δ => by rw [map_smul,hf,LinearMap.smul_apply]⟩

private theorem detects (ω : Diff) (ne : ω ≠ 0) :
    ∃ δ : Vel, δ.liftKaehlerDifferential ω ≠ 0 := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show ω ∉ (⊥ : Submodule K Diff) from ne)
  let e := KaehlerDifferential.linearMapEquivDerivation E K (M := K)
  refine ⟨e f,?_⟩
  change e.symm (e f) ω ≠ 0
  rwa [e.symm_apply_apply]

/-- The same nonzero form can be detected with the arithmetic
bounds on any prescribed finite list. -/
theorem detects_on (y : κ → K) {ω : Diff} (ne : ω ≠ 0) :
    ∃ δ : Vel, ShortAt y (δ ∘ y) ∧ δ.liftKaehlerDifferential ω ≠ 0 := by
  classical
  obtain ⟨s,hs⟩ := finite_support ω
  let t := s ∪ Finset.univ.image y
  let e : κ → t := fun i => ⟨y i,Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  let z : t → K := Subtype.val
  obtain ⟨f,hf⟩ := hs t Finset.subset_union_left
  obtain ⟨D,move⟩ := detects ω ne
  by_contra! fail
  have ker : Submodule.span K
      {v | ShortAt z v ∧ ∃ δ : Vel, δ ∘ z = v} ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨h,δ,rfl⟩
    exact (hf δ).symm.trans (fail δ (h.restrict e))
  exact move ((hf D).trans (ker (relative_short_span le_rfl D z)))

private theorem avoid {F : Type} [Field F] [CharZero F] {a b : F} (ne : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, a - n * b ≠ 0 := by
  apply eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro m hm n hn
  have p : a = (m : F)*b := sub_eq_zero.mp (not_not.mp hm)
  have q : a = (n : F)*b := sub_eq_zero.mp (not_not.mp hn)
  have h : b ≠ 0 := by
    intro hb
    exact ne.elim (fun ha => ha (by rw [p,hb,mul_zero])) (fun h => h hb)
  exact Nat.cast_injective (mul_right_cancel₀ h (p.symm.trans q))

private theorem combine (δ δ' : Vel) (n : ℕ) (ω : Diff) :
    (δ - (n : K) • δ').liftKaehlerDifferential ω =
      δ.liftKaehlerDifferential ω - n * δ'.liftKaehlerDifferential ω := by
  let e := (KaehlerDifferential.linearMapEquivDerivation E K (M := K)).symm
  change e (δ - (n : K) • δ') ω = e δ ω - n * e δ' ω
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]

/-- A single derivative detects a finite set of nonzero forms.
Integral combinations preserve the common residue direction. -/
theorem simultaneous (y : κ → K) (s : Finset Diff) :
    ∃ δ : Vel, ShortAt y (δ ∘ y) ∧
      ∀ ω ∈ s, ω ≠ 0 → δ.liftKaehlerDifferential ω ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,ShortAt.zero y,by simp⟩
  | @insert ω s _ ih =>
    obtain ⟨δ,hδ,good⟩ := ih
    by_cases zero : ω = 0
    · exact ⟨δ,hδ,by simpa [zero] using good⟩
    obtain ⟨δ',hδ',move⟩ := detects_on y zero
    have ev : ∀ᶠ n : ℕ in cofinite, ∀ z ∈ insert ω s, z ≠ 0 →
        (δ - (n : K) • δ').liftKaehlerDifferential z ≠ 0 := by
      refine (Finset.finite_toSet (insert ω s)).eventually_all.mpr ?_
      intro z hz
      by_cases nz : z = 0
      · simp [nz]
      have either : δ.liftKaehlerDifferential z ≠ 0 ∨ δ'.liftKaehlerDifferential z ≠ 0 := by
        rcases Finset.mem_insert.mp hz with rfl|mem
        · exact Or.inr move
        exact Or.inl (good _ mem nz)
      exact (avoid either).mono fun n hn _ => by rwa [combine]
    obtain ⟨n,hn⟩ := ev.exists
    have mem : (n : K) ∈ integers L ⊓ growthRate.integer := natCast_mem _ n
    exact ⟨δ - (n : K) • δ',hδ.sub (hδ'.scale mem),hn⟩

variable (L) in
/-- One ultrafilter on the space of derivations enforces every
finite tuple test and separates every nonzero relative differential.
The derivation can depend on the finite collection of tests. -/
theorem common_tests :
    ∃ W : Ultrafilter (Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L)),
      (∀ {σ : Type} [Fintype σ] (y : σ → Hyperrat L), ∀ᶠ δ : Vel in W, ShortAt y (δ ∘ y)) ∧
      ∀ ω : KaehlerDifferential (smallHeightField L) (Hyperrat L), ω ≠ 0 →
        ∀ᶠ δ : Vel in W, δ.liftKaehlerDifferential ω ≠ 0 := by
  classical
  let I := Finset (Hyperrat L) × Finset (KaehlerDifferential (smallHeightField L) (Hyperrat L))
  let V := Ultrafilter.of (atTop : Filter I)
  let t (i : I) : i.1 → Hyperrat L := Subtype.val
  choose f good separate using fun i : I => simultaneous (t i) i.2
  refine ⟨V.map f,?_,?_⟩
  · intro σ inst y
    let s := Finset.univ.image y
    apply Filter.eventually_map.mpr
    filter_upwards [(eventually_ge_atTop ((s,∅) : I)).filter_mono
      (Ultrafilter.of_le atTop)] with i hi
    have incl : s ⊆ i.1 := hi.1
    let e : σ → i.1 := fun j => ⟨y j,incl (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
    exact (good i).restrict e
  intro ω ne
  apply Filter.eventually_map.mpr
  filter_upwards [(eventually_ge_atTop ((∅,{ω}) : I)).filter_mono
    (Ultrafilter.of_le atTop)] with i hi
  exact separate i ω (hi.2 (Finset.mem_singleton_self ω)) ne

/-- Evaluate a relative form against a varying scalar derivation.
The values lie in a second ultrapower. -/
def evaluateForm (W : Ultrafilter Vel) : Diff →ₗ[K] (Filter.Germ (W : Filter Vel) K) where
  toFun ω := ↑(fun δ : Vel => δ.liftKaehlerDifferential ω)
  map_add' ω η := by
    change ↑(fun δ : Vel => δ.liftKaehlerDifferential (ω + η)) =
      (↑(fun δ : Vel => δ.liftKaehlerDifferential ω + δ.liftKaehlerDifferential η) :
        Filter.Germ (W : Filter Vel) K)
    simp only [map_add]
  map_smul' a ω := by
    change ↑(fun δ : Vel => δ.liftKaehlerDifferential (a • ω)) =
      (↑(fun δ : Vel => a • δ.liftKaehlerDifferential ω) : Filter.Germ (W : Filter Vel) K)
    simp only [map_smul]

theorem faithful_evaluation (W : Ultrafilter Vel)
    (faithful : ∀ ω : Diff, ω ≠ 0 → ∀ᶠ δ : Vel in W, δ.liftKaehlerDifferential ω ≠ 0) :
    Function.Injective (evaluateForm W) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro ω eq
  by_contra ne
  have h : ∀ᶠ δ : Vel in W, δ.liftKaehlerDifferential ω = 0 :=
    Filter.Germ.coe_eq.mp (show (↑(fun δ : Vel => δ.liftKaehlerDifferential ω) :
      Filter.Germ (W : Filter Vel) K) = ↑(fun _ : Vel => (0 : K)) from eq)
  obtain ⟨_,zero,nz⟩ := (h.and (faithful ω ne)).exists
  exact nz zero

/-- The derivation obtained by evaluating the universal differential. -/
def velocity (W : Ultrafilter Vel) : Derivation E K (Filter.Germ (W : Filter Vel) K) :=
  (evaluateForm W).compDer (KaehlerDifferential.D E K)

theorem velocity_apply (W : Ultrafilter Vel) (x : K) :
    velocity W x = ↑(fun δ : Vel => δ x) := by
  change (↑(fun δ : Vel => δ.liftKaehlerDifferential (KaehlerDifferential.D E K x)) :
    Filter.Germ (W : Filter Vel) K) = _
  simp only [Derivation.liftKaehlerDifferential_comp_D]

theorem differential_zero (x : K) :
    KaehlerDifferential.D E K x = 0 ↔ x ∈ smallHeightField L := by
  constructor
  · intro zero
    apply mem_smallHeightField_of_isAlgebraic
    apply Derivation.isAlgebraic_of_forall_apply_eq_zero
    intro δ
    rw [← Derivation.liftKaehlerDifferential_comp_D δ,zero,map_zero]
  intro low
  exact (KaehlerDifferential.D E K).map_algebraMap ⟨x,low⟩

variable (L) in
/-- An injective evaluation of the full cotangent space, with the
short bounds on each finite tuple. Its derivative has exactly the
low field as kernel. -/
theorem faithful_short :
    ∃ W : Ultrafilter Vel,
      (∀ {σ : Type} [Fintype σ] (y : σ → K), ∀ᶠ δ : Vel in W, ShortAt y (δ ∘ y)) ∧
      Function.Injective (velocity W).liftKaehlerDifferential ∧
      ∀ x : K, velocity W x = 0 ↔ x ∈ smallHeightField L := by
  obtain ⟨W,short,sep⟩ := common_tests L
  have inj := faithful_evaluation W sep
  have eq : (velocity W).liftKaehlerDifferential = evaluateForm W :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.liftKaehlerDifferential_comp _)
  refine ⟨W,short,eq.symm ▸ inj,fun x => ?_⟩
  change evaluateForm W (KaehlerDifferential.D E K x) = 0 ↔ _
  rw [← map_zero (evaluateForm W),inj.eq_iff,differential_zero]

/-- A derivation with the same bounds on every singleton, valued
in the original field, must vanish. -/
theorem short_everywhere_zero (δ : Vel)
    (all : ∀ x : K, ShortAt (fun _ : Unit => x) (fun _ => δ x)) : δ = 0 := by
  refine common_denominator_zero δ (a := 1) one_ne_zero ?_
  intro x hx
  rw [one_mul]
  exact ((all x).divisible ()).mem le_rfl hx

end ArithmeticLine
