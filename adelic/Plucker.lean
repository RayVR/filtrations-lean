import Minors
import ShortSpan

/-!
# Integral Plücker coordinates of the logarithmic tangent space

A family of derivations presents the tangent space on a tuple
if its evaluations span all relative evaluations and a minor is
nonzero. Up to one common scalar the logarithmic minors have
integral representatives bounded by the radical. The choice of a
short basis does not enter the statement.
-/

noncomputable section

open Filter Hyperrat Set UniqueFactorizationMonoid FunctionField TensorProduct
open scoped NNReal

namespace ArithmeticLine

variable {ι κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ] {U : Ultrafilter ι} {L : U.Scale}
variable {k : IntermediateField ℚ (Hyperrat L)}
local notation "A" => (integers L)
local notation "B" => (lowIntegers L)
local notation "K" => (Hyperrat L)
local notation "Vel" => Derivation k (Hyperrat L) (Hyperrat L)

variable {y : κ → Hyperrat L} {D : σ → Derivation k (Hyperrat L) (Hyperrat L)}
    {x r : integers L} {n : ι → ℤ}

/-- Replace one column by a short one without killing the chosen minor.
The determinant is a linear functional in that column. -/
private theorem replace_column (hk : k ≤ smallHeightField L) (I : σ → κ) (nz : logJacobian D (y ∘ I) ≠ 0) (b : σ) :
    ∃ d : Vel, ShortAt y (d ∘ y) ∧ logJacobian (Function.update D b d) (y ∘ I) ≠ 0 := by
  let T : Matrix σ σ K := Matrix.of fun i j => D j (y (I i)) / y (I i)
  let f : (κ → K) →ₗ[K] K :=
    { toFun := fun v => (T.updateCol b (fun i => v (I i) / y (I i))).det
      map_add' := by
        intro v w
        simp only [Pi.add_apply,add_div]
        exact Matrix.det_updateCol_add T b (fun i => v (I i) / y (I i))
          (fun i => w (I i) / y (I i))
      map_smul' := by
        intro a v
        simp only [Pi.smul_apply,smul_eq_mul,mul_div_assoc,RingHom.id_apply]
        exact Matrix.det_updateCol_smul T b a (fun i => v (I i) / y (I i)) }
  have eval (d : Vel) : f (d ∘ y) = logJacobian (Function.update D b d) (y ∘ I) := by
    change (T.updateCol b (fun i => d (y (I i)) / y (I i))).det = _
    unfold logJacobian
    congr 1
    ext i j
    by_cases e : j = b
    · simp [e]
    simp [e,T]
  by_contra! fail
  have ker : Submodule.span K
      {u | ShortAt y u ∧ ∃ d : Vel, d ∘ y = u} ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨h,d,rfl⟩
    exact (eval d).trans (fail d h)
  have zero : f (D b ∘ y) = 0 := ker (relative_short_span hk (D b) y)
  rw [eval,Function.update_eq_self] at zero
  exact nz zero

/-- Every independent set of coordinates can be tested by short derivations. -/
theorem short_minor (hk : k ≤ smallHeightField L) (I : σ → κ) (nz : logJacobian D (y ∘ I) ≠ 0) :
    ∃ δ : σ → Vel, (∀ b, ShortAt y (δ b ∘ y)) ∧ logJacobian δ (y ∘ I) ≠ 0 := by
  suffices h : ∀ s : Finset σ, ∃ δ : σ → Vel, (∀ b ∈ s, ShortAt y (δ b ∘ y)) ∧
      logJacobian δ (y ∘ I) ≠ 0 by
    obtain ⟨δ,hδ,nonzero⟩ := h Finset.univ
    exact ⟨δ,fun b => hδ b (Finset.mem_univ _),nonzero⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D,by simp,nz⟩
  | @insert b s _ ih =>
    obtain ⟨δ,hδ,nonzero⟩ := ih
    obtain ⟨d,hd,move⟩ := replace_column hk I nonzero b
    refine ⟨Function.update δ b d,?_,move⟩
    intro j hj
    by_cases e : j = b
    · simpa [e] using hd
    rw [Function.update_of_ne e]
    exact hδ _ ((Finset.mem_insert.mp hj).resolve_left e)

omit [Fintype κ] in
/-- All maximal minors change by the same scalar. -/
private theorem change_minor (δ : σ → Vel)
    (full : ∀ d : Vel, ∃ c : σ → K, ∀ j, d (y j) = ∑ b, D b (y j) * c b) :
    ∃ s : K, ∀ J : σ → κ, logJacobian δ (y ∘ J) = logJacobian D (y ∘ J) * s := by
  choose c eq using fun j => full (δ j)
  let M : Matrix σ σ K := Matrix.of fun i j => c j i
  refine ⟨M.det,fun J => ?_⟩
  rw [logJacobian,logJacobian,← Matrix.det_mul]
  congr 1
  ext i j
  simp [M,Matrix.mul_apply,eq,Finset.sum_div,div_mul_eq_mul_div]

/-- One scalar makes all Plücker coordinates integral with growth
at most that of the radical. The initial presentation need not be short. -/
theorem plucker_integral (hk : k ≤ smallHeightField L)
    (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (nx : x ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (ne : ∀ j, y j ≠ 0)
    (support : ∀ j, (x : K) * y j ∈ A ∧ (x : K) / y j ∈ A)
    (I : σ → κ) (nz : logJacobian D (y ∘ I) ≠ 0)
    (full : ∀ d : Vel, ∃ c : σ → K, ∀ j, d (y j) = ∑ b, D b (y j) * c b) :
    ∃ u : K, u ≠ 0 ∧ ∀ J : σ → κ, u * logJacobian D (y ∘ J) ∈ A ∧
      growthRate (u * logJacobian D (y ∘ J)) ≤ growthRate (r : K) := by
  obtain ⟨δ,short,move⟩ := short_minor hk I nz
  obtain ⟨s,h⟩ := change_minor δ full
  have rs : (r : K) ≠ 0 := (ne_zero_iff hr).mpr (.of_forall fun _ =>
    Int.cast_ne_zero.mpr radical_ne_zero)
  have ns : s ≠ 0 := fun hs => move (by rw [h,hs,mul_zero])
  refine ⟨(r : K) * s,mul_ne_zero rs ns,fun J => ?_⟩
  rw [mul_assoc,mul_comm s,← h]
  refine ⟨minor_integral hn nx hr ne support short J,?_⟩
  rw [map_mul]
  exact mul_le_of_le_one_right zero_le (minor_growth short J)

/-- Height bound in terms of the cotangent fibres. The tuple P
represents the maximal minors. Primitivity means that any scalar
making P integral has negligible denominator. -/
theorem plucker_bound (hk : k ≤ smallHeightField L)
    (nx : x ≠ 0) (ne : ∀ j, y j ≠ 0)
    (support : ∀ j, (x : K) * y j ∈ A ∧ (x : K) / y j ∈ A)
    (I : σ → κ) (nz : logJacobian D (y ∘ I) ≠ 0)
    (full : ∀ d : Vel, ∃ c : σ → K, ∀ j, d (y j) = ∑ b, D b (y j) * c b)
    {P : (σ → κ) → K}
    (repr : ∃ q : K, q ≠ 0 ∧ ∀ J, P J = q * logJacobian D (y ∘ J))
    (primitive : ∀ t : K, (∀ J, t * P J ∈ A) → t ∈ smallDenominatorRing L)
    {a : A} (na : a ≠ 0)
    (covers : ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      x ∈ M → (∃ z ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A z ≠ 0) → a ∈ M)
    (J : σ → κ) : growthRate (P J) ≤ growthRate (a : K) := by
  obtain ⟨m,hm : ↑(fun i => (m i : ℚ)) = (x : K).val⟩ := x.2
  obtain ⟨r,hr⟩ := radical_germ hm nx
  obtain ⟨u,nu,h⟩ := plucker_integral hk hm nx hr ne support I nz full
  obtain ⟨q,nq,eq⟩ := repr
  have e (T) : u/q * P T = u * logJacobian D (y ∘ T) := by
    rw [eq,← mul_assoc,div_mul_cancel₀ _ nq]
  have lower := one_le_growthRate (primitive (u/q) (fun T => (e T).symm ▸ (h T).1))
    (div_ne_zero nu nq)
  have upper := (h J).2
  rw [← e J,map_mul] at upper
  exact (le_mul_of_one_le_left zero_le lower).trans
    (upper.trans (growth_of_cover hm nx hr na covers))

end ArithmeticLine
