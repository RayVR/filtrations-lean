import MarkMarginal
import DegreeFromNorms

/-!
# Local degrees determined by marked squared norms

One more mark on a disjoint sample recovers the local degree
in any direction in the image. The same samples work on the
two projective lines. A real degree bound is unnecessary.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Infinite L]
    {A : FiltrationCone F} {B : FiltrationCone E}
    {p : L ↪ OnePoint F} {q : L ↪ OnePoint E} {f : A → B}
    (same : ∀ {I : Type} [Fintype I] (e : I ↪ L) (z : I → A),
      ‖hnFiltration (e.trans q) (f ∘ z)‖^2 = ‖hnFiltration (e.trans p) z‖^2)

variable {X : LimitBundleFiltration A} {Y : LimitBundleFiltration B}

local notation "K" n:max => Fin ((n+1)^2)
local notation "t" n:max => (↑(n+1 : ℕ) : ℝ≥0)⁻¹

private theorem sample_inverse :
    Tendsto (fun n : ℕ => ((Fintype.card (K n) : ℝ≥0) * (t n))⁻¹) atTop (𝓝 0) := by
  have eq (n : ℕ) : (Fintype.card (K n) : ℝ≥0) * (t n) = (↑(n+1 : ℕ) : ℝ≥0) := by
    rw [Fintype.card_fin,Nat.cast_pow,sq,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  simp_rw [eq]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

include same

theorem local_from_norms (hx : X ∈ hnClosure A) (hy : Y ∈ hnClosure B)
    (eq : ∀ i, Y.fibre (q i) = f (X.fibre (p i))) (s : L) (v : A) :
    localParabolicDegree (q s) (f v) Y = localParabolicDegree (p s) v X := by
  obtain ⟨u,avoid⟩ := (eventually_cofinite_ne s).exists_embedding
  have l := (sparse_reconstruction (by
    intro I _ ν z a off r le
    exact adelic_full_contact z off le) (u.trans p)).mp hx
  have r := (sparse_reconstruction (by
    intro I _ ν z a off r le
    exact adelic_full_contact z off le) (u.trans q)).mp hy
  let e : ∀ n : ℕ, (K n) ↪ L := fun _ => Fin.valEmbedding.trans u
  let μ : ∀ n : ℕ, (K n) ⊕ Unit ↪ L := fun n =>
    ⟨Sum.elim (e n) fun _ => s,(e n).injective.sumElim
      (Function.injective_of_subsingleton _) fun i _ he => avoid i.val he⟩
  let z : ∀ n : ℕ, (K n) → A := fun n i => (t n) • X.fibre (p (e n i))
  let w : ∀ n : ℕ, (K n) → B := fun n i => (t n) • Y.fibre (q (e n i))
  have lp := marginal_limit (J := fun n => K n) (s := p s)
    (fun n => (μ n).trans p) (fun _ => rfl) z v sample_inverse l
  have lq := marginal_limit (J := fun n => K n) (s := q s)
    (fun n => (μ n).trans q) (fun _ => rfl) w (f v) sample_inverse r
  refine tendsto_nhds_unique_of_eventuallyEq lq lp (Eventually.of_forall fun n => ?_)
  have weights : w n = f ∘ z n := by
    funext i
    simp only [w,z,eq,(weights_from_norms same).map_smul,Function.comp_apply]
  have full : Sum.elim (w n) (fun _ : Unit => f v) = f ∘ Sum.elim (z n) (fun _ => v) := by
    rw [weights]
    funext i
    cases i <;> rfl
  dsimp only
  rw [full,same (μ n),weights]
  exact congrArg₂ (· * ·) rfl (congrArg₂ (· - ·) rfl (same (e n) (z n)))

end JetGeometry
