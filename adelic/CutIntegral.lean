import BasisCuts
import SignedLevels

/-!
# The integral of the dimension at a cut

For the linear code with check columns v, the partial
syndrome belongs to the intersection of the column spans
on the two sides. The dimension of this intersection
is the rank excess at the cut. Integration gives exactly
the difference between the heaviest and lightest bases.

The cut convention follows Appendix A of Arithmetic
tensor geometry. Threshold ties stay on the lower side.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Bases
variable {K I : Type} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {v : I → E} {s t b : Finset I}
variable [Fintype I]
open MeasureTheory

def side (K : Type) [Field K] [Module K E] (v : I → E) (s : Set I) :=
  Submodule.span K (v '' s)

def state (K : Type) [Field K] [Module K E] (v : I → E) (s : Set I) :=
  side K v s ⊓ side K v sᶜ

def excess (K : Type) [Field K] [Module K E] (v : I → E) (s : Set I) : ℝ :=
  finrank K (side K v s) + (finrank K (side K v sᶜ) : ℝ) -
    finrank K (Submodule.span K (range v))

variable (K v)

theorem state_rank (s : Set I) : (finrank K (state K v s) : ℝ) = excess K v s := by
  let _ : FiniteDimensional K (side K v s) :=
    FiniteDimensional.span_of_finite K ((Set.toFinite s).image v)
  let _ : FiniteDimensional K (side K v sᶜ) :=
    FiniteDimensional.span_of_finite K ((Set.toFinite sᶜ).image v)
  have e : side K v s ⊔ side K v sᶜ = Submodule.span K (range v) := by
    rw [side,side,← Submodule.span_union,← image_union,union_compl_self,image_univ]
  have q := Submodule.finrank_sup_add_finrank_inf_eq (side K v s) (side K v sᶜ)
  rw [e] at q
  have h := congrArg (fun n : ℕ => (n : ℝ)) q
  simp only [Nat.cast_add] at h
  unfold state excess
  linarith only [h]

def width (K : Type) [Field K] [Module K E] (v : I → E) (x : I → ℝ) (t : ℝ) : ℝ :=
  finrank K (state K v {i | t < x i})

theorem cut_integral (x : I → ℝ) :
    Integrable (width K v x) ∧
    (∫ t, width K v x t) = best K v x + best K v (-x) := by
  obtain ⟨c,hc,ec⟩ := attained K v x
  obtain ⟨d,hd,ed⟩ := attained K v (-x)
  have split : width K v x = levelSum x c - levelSum x d := by
    funext t
    have high := greedy hc ec (fun i => t < x i)
      (fun i hi j hj => (le_of_not_gt hj).trans_lt hi)
    have low := greedy hd ed (fun i => x i ≤ t)
      (fun i hi j hj => neg_lt_neg (hi.trans_lt (lt_of_not_ge hj)))
    have e : {i | t < x i}ᶜ = {i | x i ≤ t} := by ext; simp
    rw [width,state_rank,excess,e,side,side,high,low,Pi.sub_apply,above,below,
      full_size hc,full_size hd]
    rcases lt_or_ge t 0 with h|h
    · rw [ite_eq_left h,ite_eq_right h.not_ge]
      ring
    rw [ite_eq_right h.not_gt,ite_eq_left h]
    ring
  obtain ⟨ic,vc⟩ := levels_integral x c
  obtain ⟨id',vd⟩ := levels_integral x d
  rw [split]
  refine ⟨ic.sub id',?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub ic id',vc,vd,ec,← ed]
  simp [sub_eq_add_neg]

end HeightGeometry.Bases
