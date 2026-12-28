import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod

/-!
# What the images of subspaces determine

Fix the automorphism of the coefficient field. Even the images of every
subspace under every iterate determine a semilinear map only up to a
scalar. A single reference coordinate removes this ambiguity.

The example uses the generic fibre over the rational function field
of the projective line. It makes no assumption about an arithmetic curve.
-/

noncomputable section

namespace Filtrations.Arithmetic

open Submodule

section Semilinear

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {σ : k →+* k} [RingHomSurjective σ] {f g : V →ₛₗ[σ] V}

private theorem scalar_on_lines (h : ∀ M : Submodule k V, M.map f = M.map g) (x : V) :
    ∃ c : k, c ≠ 0 ∧ c • f x = g x := by
  have hl := h (span k {x})
  rw [map_span, map_span, Set.image_singleton, Set.image_singleton] at hl
  obtain ⟨c,hc⟩ := span_singleton_eq_span_singleton.mp hl
  exact ⟨c,c.ne_zero,hc⟩

/-- Equality on every subspace forces the same scalar on all lines.
This also covers maps with a nontrivial kernel. -/
theorem subspace_images_iff :
    (∀ M : Submodule k V, M.map f = M.map g) ↔
      ∃ c : k, c ≠ 0 ∧ ∀ x, c • f x = g x := by
  classical
  have surj : Function.Surjective σ := RingHomSurjective.is_surjective
  constructor
  · intro h
    have line := scalar_on_lines h
    by_cases z : ∀ x, f x = 0
    · refine ⟨1,one_ne_zero,fun y => ?_⟩
      obtain ⟨d,_,hd⟩ := line y
      rw [z,smul_zero] at hd
      rw [z,smul_zero,hd]
    push_neg at z
    obtain ⟨x,hx⟩ := z
    obtain ⟨c,hc,hcx⟩ := line x
    refine ⟨c,hc,fun y => ?_⟩
    by_cases dep : ∃ r : k, r • f x = f y
    · obtain ⟨r,hr⟩ := dep
      obtain ⟨s,hs⟩ := surj r
      obtain ⟨d,_,hd⟩ := line (y - s • x)
      rw [map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, hs, hr, sub_self, smul_zero] at hd
      rw [← hr, smul_comm, hcx]
      exact (sub_eq_zero.mp hd.symm).symm
    obtain ⟨d,_,hd⟩ := line y
    obtain ⟨e,_,he⟩ := line (x+y)
    rw [map_add, map_add, smul_add, ← hcx, ← hd] at he
    have eq : (e-d) • f y = (c-e) • f x := by
      rw [sub_smul,sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)
    have ed : e = d := by
      by_contra ne
      refine dep ⟨(e-d)⁻¹ * (c-e),?_⟩
      rw [mul_smul, ← eq, inv_smul_smul₀ (sub_ne_zero.mpr ne)]
    rw [ed] at he
    have dc : d = c := smul_left_injective k hx (add_right_cancel he)
    exact dc ▸ hd
  · rintro ⟨c,hc,eq⟩ M
    ext y
    rw [mem_map,mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨d,hd⟩ := surj c⁻¹
      exact ⟨d • x,M.smul_mem _ hx,by rw [map_smulₛₗ,hd,← eq,inv_smul_smul₀ hc]⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨d,hd⟩ := surj c
      exact ⟨d • x,M.smul_mem _ hx,by rw [map_smulₛₗ,hd,eq]⟩

/-- More iterates do not resolve the scalar. -/
theorem iterated_images_iff :
    (∀ (n : ℕ) (M : Submodule k V), (⇑f)^[n] '' (M : Set V) = (⇑g)^[n] '' (M : Set V)) ↔
      ∃ c : k, c ≠ 0 ∧ ∀ x, c • f x = g x := by
  rw [← subspace_images_iff]
  constructor
  · intro h M
    apply SetLike.coe_injective
    simpa only [map_coe, Function.iterate_one] using h 1 M
  · intro h n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro M
      rw [Function.iterate_succ,Function.iterate_succ,Set.image_comp,Set.image_comp,
        ← map_coe, ← map_coe, h M]
      exact ih _

omit [RingHomSurjective σ] in
/-- On the affine chart a line records the value of the map. -/
theorem with_reference_iff (x : V) :
    span k {((1 : k), f x)} = span k {((1 : k), g x)} ↔ f x = g x := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := span_singleton_eq_span_singleton.mp h
    change (c : k) • ((1 : k), f x) = ((1 : k),g x) at hc
    have one : (c : k) = 1 := by simpa using congrArg Prod.fst hc
    simpa [one] using congrArg Prod.snd hc
  · intro eq
    rw [eq]

/-- One additional line suffices when its image is nonzero. -/
theorem recover_from_one_line (h : ∀ M : Submodule k V, M.map f = M.map g)
    (x : V) (hx : f x ≠ 0)
    (ref : span k {((1 : k), f x)} = span k {((1 : k), g x)}) : f = g := by
  obtain ⟨c,_,hc⟩ := subspace_images_iff.mp h
  have eq := (with_reference_iff x).mp ref
  have one : c = 1 := smul_left_injective k hx ((hc x).trans (eq.symm.trans (one_smul k _).symm))
  ext y
  simpa [one] using hc y

end Semilinear

/-- Multiplication by t and by -t give identical images at every
iterate, even on arbitrary additive subgroups. -/
theorem sign_images {K : Type*} [Field K] (t : K) (n : ℕ) (M : AddSubgroup K) :
    (fun x => t^n * x) '' (M : Set K) = (fun x => (-t)^n * x) '' (M : Set K) := by
  rcases n.even_or_odd with h|h
  · rw [h.neg_pow]
  rw [h.neg_pow]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨-x,M.neg_mem hx,by simp⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨-x,M.neg_mem hx,by simp⟩

/-- Over the base field of three elements the base Frobenius is
the identity. No invertible linear change on the generic line can
intertwine the two maps. -/
theorem distinct_over_base (u : RatFunc (ZMod 3)) (hu : u ≠ 0) :
    u * RatFunc.X ≠ (-RatFunc.X) * u := by
  intro eq
  let K := RatFunc (ZMod 3)
  have diff : (1 : K) ≠ -1 := by
    intro h
    apply (show (1 : ZMod 3) ≠ -1 by decide)
    apply (algebraMap (ZMod 3) K).injective
    rw [map_neg,map_one]
    exact h
  rw [mul_comm (-RatFunc.X) u] at eq
  exact diff (mul_right_cancel₀ RatFunc.X_ne_zero
    (by rw [one_mul, neg_one_mul]; exact mul_left_cancel₀ hu eq))

end Filtrations.Arithmetic
