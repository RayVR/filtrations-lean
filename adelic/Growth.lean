import Rational

/-!
# Independent growth rates

The group of logarithmic rates contains every real number.
The valuation is trivial on the field of small height. Therefore
a rational basis of the reals lifts to algebraically independent
elements of the field of rational germs.
-/

noncomputable section

open NumberField Hyperrat Filter Topology Asymptotics Finset MvPolynomial
open scoped NNReal Cardinal

namespace ArithmeticLine

variable {I : Type} {U : Ultrafilter I} {L : U.Scale}

private theorem growth_nonneg (L : U.Scale) {r : ℝ} (hr : 0 ≤ r) :
    ∃ a : Hyperrat L, (growthRate a : ℝ) = Real.exp r := by
  let m (i) := ⌊Real.exp (r * L.1 i)⌋₊ + 1
  let f (i) := (m i : ℚ)
  have pos (i) : 0 < (m i : ℝ) := by unfold m; positivity
  have upper : ∀ᶠ i in U, (m i : ℝ) ≤ Real.exp (r * L.1 i) * 2 := by
    filter_upwards [L.eventually_pos] with i hi
    unfold m
    push_cast
    linarith [Nat.floor_le (Real.exp_pos (r * L.1 i)).le,
      Real.one_le_exp (mul_nonneg hr hi.le)]
  have bd : (fun i => absLogHeight₁ (f i)) =O[U] L.1 := by
    refine IsBigO.trans (absLogHeight₁_isBigO ?_)
      (((isBigO_refl L.1 U).const_mul_left r).add (L.const_isLittleO (Real.log 2)).isBigO)
    filter_upwards [upper] with i hi
    unfold f
    rw [absLogHeight₁_natCast,Real.log_le_iff_le_exp (pos i),
      Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hi
  let a : Hyperrat L := ⟨f,f,bd,rfl⟩
  let c : ℝ≥0 := ⟨Real.exp r,(Real.exp_pos r).le⟩
  let e (i) := Real.exp (r * L.1 i)
  have tend : Tendsto (fun i => |e i| ^ (L.1 i)⁻¹) U (𝓝 (c:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [L.eventually_pos] with i hi
    simp [e,c,abs_of_pos (Real.exp_pos _),← Real.exp_mul,hi.ne']
    rfl
  have t := tendsto_growthRate (a := a) (x := f) rfl
  refine ⟨a,congrArg NNReal.toReal (show growthRate a = c from le_antisymm ?_ ?_)⟩
  · apply le_of_tendsto_rpow t tend (L.const_isLittleO (Real.log 2))
    filter_upwards [upper] with i hi
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
    simpa [f,e,abs_of_pos (Real.exp_pos _),mul_comm] using hi
  apply le_of_tendsto_rpow tend t (L.const_isLittleO 0)
  apply Eventually.of_forall
  intro i
  have le : e i ≤ (m i : ℝ) := by
    simpa [e,m] using (Nat.lt_floor_add_one (Real.exp (r * L.1 i))).le
  simpa [f,e,abs_of_pos (Real.exp_pos _)] using le

theorem growth_surjective (L : U.Scale) (r : ℝ) :
    ∃ a : Hyperrat L, (growthRate a : ℝ) = Real.exp r := by
  rcases le_total 0 r with h|h
  · exact growth_nonneg L h
  obtain ⟨a,ha⟩ := growth_nonneg L (neg_nonneg.mpr h)
  exact ⟨a⁻¹,by rw [map_inv₀,NNReal.coe_inv,ha,Real.exp_neg,inv_inv]⟩

theorem growth_constant {a : Hyperrat L} (mem : a ∈ smallHeightField L) (ne : a ≠ 0) :
    growthRate a = 1 := by
  obtain ⟨d,le⟩ := mem_smallHeightField.mp mem
  exact le_antisymm le (one_le_growthRate d ne)

/-- The constants form a proper subfield at every divergent scale. -/
theorem nonconstant (L : U.Scale) : ∃ u : Hyperrat L, u ∉ smallHeightField L := by
  obtain ⟨u,h⟩ := growth_surjective L 1
  have ne : u ≠ 0 := fun e => by
    simp [e] at h
    exact (Real.exp_pos 1).ne h
  refine ⟨u,fun mem => ?_⟩
  rw [growth_constant mem ne,NNReal.coe_one] at h
  exact (Real.one_lt_exp_iff.mpr one_pos).ne h

variable {J : Type} (b : Module.Basis J ℚ ℝ)

private theorem exponent (m : J →₀ ℕ) (j : J) :
    (b.coord j) (∑ i ∈ m.support, m i • b i) = m j := by
  classical
  rw [map_sum]
  simp only [map_nsmul]
  simp only [Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,nsmul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
  split
  · rfl
  rename_i hn
  simp [Finsupp.notMem_support_iff.mp hn]

/-- If the monomials have distinct growth rates, no nonzero
polynomial over the low field can vanish. -/
theorem independent_of_products (a : J → Hyperrat L) (ne : ∀ j, a j ≠ 0)
    (distinct : Function.Injective fun m : J →₀ ℕ =>
      ∏ i ∈ m.support, (growthRate (a i) : ℝ) ^ m i) :
    AlgebraicIndependent (smallHeightField L) a := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p root
  by_contra nonzero
  let f (m : J →₀ ℕ) := aeval a (monomial m (p.coeff m))
  have mass (m) (hm : m ∈ p.support) :
      (growthRate (f m) : ℝ) = ∏ i ∈ m.support, (growthRate (a i) : ℝ) ^ m i := by
    have c : p.coeff m ≠ 0 := mem_support_iff.mp hm
    have unit : growthRate (algebraMap (smallHeightField L) (Hyperrat L) (p.coeff m)) = 1 :=
      growth_constant (p.coeff m).2 ((map_ne_zero_iff _ (algebraMap _ _).injective).mpr c)
    simp only [f,aeval_monomial,map_mul,unit,one_mul,Finsupp.prod,map_prod,map_pow,
      NNReal.coe_prod,NNReal.coe_pow]
  have sum : ∑ m ∈ p.support, f m = 0 := by
    unfold f
    rw [← map_sum,← p.as_sum]
    exact root
  obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp nonzero)
  have nz : growthRate (f k) ≠ 0 := by
    apply mt NNReal.coe_eq_zero.mpr
    rw [mass k hk]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
      (NNReal.coe_ne_zero.mpr (by simp [ne i]))
  obtain ⟨i,hi,j,hj,diff,_,_,eq⟩ := growthRate.exists_map_eq_of_map_sum_eq_zero
    (f := f) hk nz (by rw [sum,map_zero])
  exact diff (distinct ((mass i hi).symm.trans (by rw [eq,mass j hj])))

/-- The logarithms of the rates in a basis distinguish the monomials. -/
theorem independent_of_rates (a : J → Hyperrat L)
    (rates : ∀ j, (growthRate (a j) : ℝ) = Real.exp (b j)) :
    AlgebraicIndependent (smallHeightField L) a := by
  apply independent_of_products a
  · intro j e
    exact (Real.exp_pos _).ne (by simpa [e] using rates j)
  intro i j eq
  have log (m : J →₀ ℕ) :
      Real.log (∏ x ∈ m.support, (growthRate (a x) : ℝ) ^ m x) =
        ∑ x ∈ m.support, m x • b x := by
    simp only [rates]
    rw [Real.log_prod (fun _ _ => by positivity)]
    simp only [Real.log_pow,Real.log_exp,nsmul_eq_mul]
  have same := (log i).symm.trans ((congrArg Real.log eq).trans (log j))
  ext z
  have at_z := congrArg (b.coord z) same
  rw [exponent,exponent] at at_z
  exact_mod_cast at_z

/-- At every scale the field has at least continuum many
algebraically independent elements over the small-height field. -/
theorem continuum_le (L : U.Scale) :
    Cardinal.continuum ≤ Algebra.trdeg (smallHeightField L) (Hyperrat L) := by
  let e := Module.Free.chooseBasis ℚ ℝ
  choose a ha using fun j => growth_surjective L (e j)
  rw [← Real.rank_rat_real, ← e.mk_eq_rank'']
  exact (independent_of_rates e a ha).cardinalMk_le_trdeg

end ArithmeticLine
