import TripleSeparation
import MarkPenalty

/-!
# Four marked points and the projective line

Three finite-height weights can be fixed in advance. For each
ordered quadruple a fourth weight selects precisely its
projective orbit. Every other orbit has a uniform deficit.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
  {A : FiltrationCone F}

local notation "T" => Option (Fin 2)
local notation "Q" => (T ⊕ Unit)
local notation "D" => Real.log (3/2)
local notation "δ" => ((49/2048 : ℝ) * D)
variable [DecidableEq F]

/-- All labels use the given height scale. No uniform height
bound is imposed. The last weight can depend on the orbit. -/
theorem four_mark_gap (A : FiltrationCone F) :
    ∃ z : T → A, (∀ i, ∃ b, HeightLE (z i) b) ∧
      ∀ μ : Q ↪ OnePoint F, ∃ w : A, (∃ b, HeightLE w b) ∧
        ∀ (ν : Q ↪ OnePoint F) (g : GL (Fin 2) F), (∀ i : T, g • ν (.inl i) = μ (.inl i)) →
          (∀ i, g • ν i = μ i) ∨
          ‖hnFiltration ν (Sum.elim z fun _ => w)‖^2 + δ ≤
          ‖hnFiltration μ (Sum.elim z fun _ => w)‖^2 := by
  obtain ⟨z,hz,gap⟩ := finite_height_triple A
  refine ⟨z,hz,fun μ => ?_⟩
  let p : T ↪ OnePoint F := Function.Embedding.inl.trans μ
  let h := hnFiltration p z
  let s := μ (.inr ())
  have off : s ∉ Set.range p := by
    rintro ⟨i,hi⟩
    exact Sum.inl_ne_inr (μ.injective hi)
  let r : ℝ≥0 := 1/2
  refine ⟨r • h.fibre s,height_smul_finite (finite_height_fibre off hz) _,fun ν g eq => ?_⟩
  let σ : Q ↪ OnePoint F := ⟨fun i => g • ν i,(MulAction.injective g).comp ν.injective⟩
  let q := σ (.inr ())
  by_cases ne : q = s
  · left
    rintro (i|⟨⟩)
    · exact eq i
    exact ne
  right
  rw [hn_norm_projective ν σ _ g (fun _ => rfl)]
  have le : r * Nat.card T ≤ 1+r := by
    norm_num [r,Nat.card_eq_fintype_card,Fintype.card_option]
  have bound := mark_difference μ σ (fun i => (eq i).symm) z le
  have sd := pow_le_pow_left₀ (by positivity : 0 ≤ (7:ℝ)/32 * Real.sqrt D) (gap p q s ne) 2
  rw [mul_pow,Real.sq_sqrt (Real.log_pos (by norm_num : (1:ℝ) < 3/2)).le] at sd
  refine le_trans (add_le_add le_rfl ?_) bound
  change δ ≤ (r:ℝ) * dist (h.fibre q) (h.fibre s)^2
  change _ ≤ dist (h.fibre q) (h.fibre s)^2 at sd
  norm_num [r]
  linarith only [sd]

/-- Once three images agree, the fourth is forced by the
equality of the squared norm functions. -/
theorem fourth_image (A : FiltrationCone F)
    (ν μ : Q ↪ OnePoint F) (g : GL (Fin 2) F)
    (base : ∀ i : T, g • ν (.inl i) = μ (.inl i))
    (same : ∀ z : Q → A, (∀ i, ∃ b, HeightLE (z i) b) →
      ‖hnFiltration ν z‖^2 = ‖hnFiltration μ z‖^2) :
    ∀ i, g • ν i = μ i := by
  obtain ⟨z,hz,test⟩ := four_mark_gap A
  obtain ⟨w,hw,all⟩ := test μ
  refine (all ν g base).resolve_right fun small => ?_
  have eq := same (Sum.elim z fun _ => w) (by rintro (i|_); exact hz i; exact hw)
  rw [eq] at small
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  linarith only [pos,small]

/-- Equality on all finite-height weight tuples characterizes
the projective orbit of an ordered quadruple. -/
theorem four_marks (A : FiltrationCone F) (ν μ : Q ↪ OnePoint F) :
    (∀ z : Q → A, (∀ i, ∃ b, HeightLE (z i) b) →
      ‖hnFiltration ν z‖^2 = ‖hnFiltration μ z‖^2) ↔
    ∃ g : GL (Fin 2) F, ∀ i, g • ν i = μ i := by
  constructor
  · intro same
    obtain ⟨g,eq⟩ := match_three (Function.Embedding.inl.trans ν) (Function.Embedding.inl.trans μ)
    exact ⟨g,fourth_image A ν μ g eq same⟩
  rintro ⟨g,eq⟩ z _
  rw [hn_norm_projective ν μ z g eq]

/-- Fix three indices. One test per further index recognizes
a projective change of coordinates on any set of points. -/
theorem anchored_marks (A : FiltrationCone F) {L : Type} (p : T ↪ L) :
    ∃ z : T → A, (∀ i, ∃ b, HeightLE (z i) b) ∧
      ∀ μ : L ↪ OnePoint F, ∃ w : (Q ↪ L) → A, (∀ e, ∃ b, HeightLE (w e) b) ∧
        ∀ ν : L ↪ OnePoint F, (∃ g : GL (Fin 2) F, ∀ i, g • ν i = μ i) ↔
          ∀ e : Q ↪ L, (∀ i, e (.inl i) = p i) →
            ‖hnFiltration (e.trans μ) (Sum.elim z fun _ => w e)‖^2 <
            ‖hnFiltration (e.trans ν) (Sum.elim z fun _ => w e)‖^2 + δ := by
  obtain ⟨z,hz,test⟩ := four_mark_gap A
  refine ⟨z,hz,fun μ => ?_⟩
  choose w hw gap using fun e : Q ↪ L => test (e.trans μ)
  refine ⟨w,hw,fun ν => ?_⟩
  constructor
  · rintro ⟨g,eq⟩ e _
    rw [hn_norm_projective (e.trans ν) (e.trans μ) _ g (fun i => eq (e i))]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  intro bound
  obtain ⟨g,eq⟩ := match_three (p.trans ν) (p.trans μ)
  refine ⟨g,fun i => ?_⟩
  by_cases h : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := h
    exact eq j
  let e : Q ↪ L := ⟨Sum.elim p fun _ => i,p.injective.sumElim
    (Function.injective_of_subsingleton _) fun j _ he => h ⟨j,he⟩⟩
  exact ((gap e (e.trans ν) g eq).resolve_right (not_le.mpr (bound e fun _ => rfl))) (.inr ())

end JetGeometry
