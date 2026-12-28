import SlopeMeans

/-!
# Sharp bounds for a query about ranks

A certificate uses one matrix, a finite set of primes, and
a nonempty list of rotations of the query. Its cost is an
eventual upper bound on the sum plus the matrix discrepancy,
divided by the list length. The least upper bound over means
is the infimum of the certificate costs. One mean attains it.
-/

noncomputable section
open Filter NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
  Gaussian.GaussianRank Gaussian.RankFamily Real Finset
open scoped House

namespace HeightGeometry.Slopes

open Means
variable {K : Type} [Field K] [NumberField K]
local notation "R" => RankFamily K
local notation "L" => smallScaleFilter K
local notation "M" => ((RankFamily K → ℝ) →ₗ[ℝ] ℝ)

/-- A finite sample of one observable. -/
def draws (f : R → ℝ) (d : List (Unit × List UnitPair)) : R → ℝ :=
  sample rotate (fun _ : Unit => f) d

theorem eval_draws {ν : M} (h : Admissible ν) {f : R → ℝ} (hf : (L).BoundedAtFilter f)
    (d : List (Unit × List UnitPair)) :
    ν (draws f d) = (d.length:ℝ) * ν f := by
  induction d with
  | nil => simp [draws,sample]
  | cons p d ih =>
    change ν (f ∘ shift rotate p.2 + draws f d) = _
    rw [map_add,h.2.1.word tendsto_rotate hf, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

omit [NumberField K] in
theorem draws_sub (f : R → ℝ) (a : ℝ) (d : List (Unit × List UnitPair)) (i : R) :
    draws (f - fun _ => a) d i = draws f d i - (d.length:ℝ)*a := by
  induction d with
  | nil => simp [draws,sample]
  | cons p d ih =>
    change f _ - a + draws (f - fun _ => a) d i = f _ + draws f d i - _
    rw [ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- The costs of all certificates for this query. -/
def quotes (f : R → ℝ) : Set ℝ :=
  {c | ∃ b, Block K b ∧ ∃ d : List (Unit × List UnitPair), 0 < d.length ∧
     ∀ᶠ i in L, b i + draws f d i ≤ (d.length:ℝ)*c}

theorem quotes_nonempty {f : R → ℝ} (hf : (L).BoundedAtFilter f) :
    (quotes f).Nonempty := by
  obtain ⟨B,hB⟩ := hf.exists_abs_le
  refine ⟨B,0,block_zero,[((),[])],by simp,?_⟩
  simpa [draws,sample,shift] using hB.mono (fun i hi => le_of_abs_le hi)

theorem lower {ν : M} (h : Admissible ν) {f : R → ℝ} (hf : (L).BoundedAtFilter f) :
    ν f ∈ lowerBounds (quotes f) := by
  rintro c ⟨b,hb,d,pos,le⟩
  have bd : (L).BoundedAtFilter (draws f d) :=
    bounded_sample tendsto_rotate (fun _ => hf) d
  have bound := h.1.mono ((block_bounded b hb).add bd)
    (show (L).BoundedAtFilter (fun _ => (d.length:ℝ) * c) from const_boundedAtFilter ..) le
  rw [map_add,h.1.map_const,eval_draws h hf] at bound
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_left (h.2.2 b hb)).trans bound) (by positivity)

theorem strict {f : R → ℝ} (hf : (L).BoundedAtFilter f) (a : ℝ) :
    (∀ ν : M, Admissible ν → ν f < a) ↔ ∃ c ∈ quotes f, c < a := by
  constructor
  · intro lt
    let u (_ : Unit) := f - fun _ => a
    have no : ¬ ∃ ν : M, Admissible ν ∧ ∀ j, 0 ≤ ν (u j) := by
      rintro ⟨ν,h,ge⟩
      have := ge ()
      rw [show u () = _ from rfl, map_sub, h.1.map_const,sub_nonneg] at this
      exact (lt ν h).not_ge this
    have bdu : ∀ j, (L).BoundedAtFilter (u j) := fun _ => hf.sub (const_boundedAtFilter ..)
    rw [simultaneous u bdu (by norm_num : (0:ℝ) < 4)] at no
    push Not at no
    obtain ⟨b,hb,d,lt'⟩ := no
    have less : ∀ᶠ i in L, b i + draws f d i < (d.length:ℝ)*a - 4 := by
      filter_upwards [lt'] with i hi
      change b i + draws (f - fun _ => a) d i < -4 at hi
      rw [draws_sub] at hi
      linarith
    have pos : 0 < d.length := by
      by_contra! hle
      have zero := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
      subst d
      obtain ⟨ν,hν⟩ := exists_admissible K
      have fr := frequent hν.1 (block_bounded b hb) (hν.2.2 b hb) (by norm_num : (0:ℝ) < 4)
      obtain ⟨i,ge,lo⟩ := (fr.and_eventually less).exists
      simp [draws,sample] at lo
      linarith
    have pos' : 0 < (d.length:ℝ) := by positivity
    refine ⟨a - 4 / d.length,⟨b,hb,d,pos,?_⟩,sub_lt_self _ (by positivity)⟩
    rw [mul_sub,mul_div_cancel₀ _ pos'.ne']
    exact less.mono fun _ hi => hi.le
  rintro ⟨c,hc,lt⟩ ν h
  exact lt_of_le_of_lt (lower h hf hc) lt

theorem sharp {f : R → ℝ} (hf : (L).BoundedAtFilter f) :
    IsGreatest {x | ∃ ν : M, Admissible ν ∧ ν f = x} (sInf (quotes f)) := by
  have le : ∀ ν : M, Admissible ν → ν f ≤ sInf (quotes f) :=
    fun _ h => le_csInf (quotes_nonempty hf) (lower h hf)
  refine ⟨?_,?_⟩
  · by_contra no
    have lt : ∀ ν : M, Admissible ν → ν f < sInf (quotes f) :=
      fun ν h => lt_of_le_of_ne (le ν h) fun eq => no ⟨ν,h,eq⟩
    obtain ⟨c,hc,lt'⟩ := (strict hf _).mp lt
    obtain ⟨ν,hν⟩ := exists_admissible K
    exact lt'.not_ge (csInf_le ⟨_,lower hν hf⟩ hc)
  rintro _ ⟨ν,hν,rfl⟩
  exact le ν hν

end HeightGeometry.Slopes
