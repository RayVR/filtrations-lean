import HarmonicSolution
import Lib.Valuation.Place.Chevalley

/-!
# Algebraicity of the fourth point

If the fourth coordinate u were transcendental, Chevalley's theorem
would allow its specialization to -1. Normalize the coefficient with
largest valuation to one. The two moment conditions survive and
the rigidity theorem then forces u = -1 before specialization.
-/

noncomputable section
open Polynomial Finset

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k : ℕ} {c : ℕ → F} {u : F}

private theorem normalize_vector (V : ValuationSubring F) (S : Finset ℕ)
    (nz : ∃ j ∈ S, c j ≠ 0) :
    ∃ (a : F) (v : ℕ → V), a ≠ 0 ∧ (∀ j ∈ S, (v j : F)*a = c j) ∧
      ∃ j ∈ S, v j = 1 := by
  obtain ⟨i,hi,ni⟩ := nz
  obtain ⟨l,hl,maxL⟩ := exists_max_image S (fun j => V.valuation (c j)) ⟨i,hi⟩
  have pos : 0 < V.valuation (c l) :=
    lt_of_lt_of_le (pos_of_ne_zero (mt (V.valuation.zero_iff).mp ni)) (maxL i hi)
  have ne : c l ≠ 0 := mt (V.valuation.zero_iff).mpr pos.ne'
  have mem (j) (hj : j ∈ S) : c j / c l ∈ V := by
    rw [← V.valuation_le_one_iff,map_div₀,div_le_one₀ pos]
    exact maxL j hj
  let v (j : ℕ) : V := if h : j ∈ S then ⟨c j / c l,mem j h⟩ else 0
  refine ⟨c l,v,ne,fun j h => ?_,l,hl,?_⟩
  · simp [v,h,div_mul_cancel₀ _ ne]
  exact Subtype.ext (by simp [v,hl,ne])

private theorem descend {S : Finset ℕ} {V : ValuationSubring F} {v : ℕ → V}
    {a : F} (na : a ≠ 0) (eq : ∀ j ∈ S, (v j : F)*a = c j)
    (h : moments S s c) : moments S s v := by
  intro T le
  apply Subtype.ext
  change V.subtype _ = V.subtype 0
  rw [map_sum,map_zero]
  apply mul_right_cancel₀ na
  rw [sum_mul,zero_mul]
  refine (sum_congr rfl ?_).trans (h T le)
  intro j hj
  rw [map_mul,value_map,mul_right_comm,ValuationSubring.subtype_apply,eq j hj]

/-- For fixed odd orders, every compatible parameter is algebraic
over the prime field. More generally it is algebraic over any base
field E of characteristic zero. -/
theorem ramification.algebraic (E : Type) [Field E] [CharZero E] [Algebra E F]
    (h : ramification s k c u)
    (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s)
    (nz : ∃ j ∈ nodes s k, c j ≠ 0) :
    IsAlgebraic E u := by
  by_contra tr
  let j := (aeval (R := E) u).toRingHom
  let f := (aeval (R := E) (-1 : AlgebraicClosure E)).toRingHom
  have inj : Function.Injective j := transcendental_iff_injective.mp tr
  obtain ⟨V,ψ,σ,_,onF,onK⟩ := j.exists_valuationSubring_comp_eq f
    (fun a ha => by rw [inj (ha.trans (map_zero _).symm),map_zero])
  let t := ψ X
  have ft : (t : F) = u := (RingHom.congr_fun onF X).trans (aeval_X u)
  have sp : σ t = -1 := (RingHom.congr_fun onK X).trans (aeval_X _)
  obtain ⟨a,v,na,eq,i,hi,one⟩ := normalize_vector V (nodes s k) nz
  have A : moments (nodes s k) s v := by
    have atOne : (X-C (1 : F))^(s+1) ∣ fibre s k c 1 := by simpa using h.1
    exact descend na eq (by simpa only [one_pow,mul_one] using fibre_moments atOne)
  have B : moments (nodes s k) s (fun l => v l * t^shift k l) := by
    refine descend na ?_ (fibre_moments h.2)
    intro l hl
    change V.subtype (v l * t^shift k l) * a = c l * u^shift k l
    rw [map_mul,map_pow,ValuationSubring.subtype_apply,ValuationSubring.subtype_apply,ft,
      mul_right_comm,eq l hl]
  have live : ∃ l ∈ nodes s k, σ (v l) ≠ 0 :=
    ⟨i,hi,by rw [one,map_one]; exact one_ne_zero⟩
  obtain ⟨b,nb,prod⟩ := local_rigidity sep hs hk degree σ sp A B live
  have nt : b ≠ 0 := fun e => nb (by rw [e,map_zero])
  have forced := eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp prod).resolve_left nt)
  have final : u = -1 := by rw [← ft,forced]; simp
  exact tr (final.symm ▸ isAlgebraic_one.neg)

end ArithmeticLine.Harmonic
