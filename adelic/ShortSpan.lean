import TangentLimit
import New.Vojta.ShortBasis.Main
import New.Corollaries.IntegerValues.Frames

/-!
# Relative short vectors span every finite evaluation

The short basis theorem gives a rational span at each sufficiently
large term. A linear functional that separates germs also separates
their terms. It therefore detects a short vector, whose logarithmic
length can be made sublinear. A finite elimination fixes the low
coefficients used to descend to a relative derivation.
-/

noncomputable section

open Filter Topology Asymptotics NumberField Set Hyperrat MvPolynomial Size Module LogTangent
  Growth GrowthScale FieldCount BinaryValues Real
open scoped NNReal

namespace ArithmeticLine

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι} {L : U.Scale}
    {y u v : κ → Hyperrat L} {k : IntermediateField ℚ (Hyperrat L)}

private theorem dot_terms (v a : κ → Hyperrat L) :
    ↑(fun i => ∑ j, point v i j * point a i j) = (∑ j, v j * a j).1 :=
  coe_sum fun _ => coe_mul coe_term coe_term

/-- A finite linear test nonzero on the prescribed derivative
is nonzero on a short tangent at almost every term. -/
private theorem sees_term (D : Derivation k (Hyperrat L) (Hyperrat L))
    (a : κ → Hyperrat L) (nonzero : (∑ j, D (y j) * a j) ≠ 0) (g : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in U, ∃ w ∈ relationTangentSpace g (point y i),
      IsShort (point y i) (ε * L.1 i) w ∧ (∑ j, w j * point a i j) ≠ 0 := by
  obtain ⟨N,bound⟩ := exists_absLogHeight₁_le y
  have big := slowest.strictMono.tendsto_atTop
  obtain ⟨s,hn,hc,hg,he⟩ := ((big.eventually_ge_atTop N).and
    ((big.eventually_ge_atTop (Fintype.card κ)).and
     (((big.comp big).eventually_ge_atTop g).and
      ((tendsto_natCast_atTop_atTop.comp big).eventually_ge_atTop (1/ε))))).exists
  let B := tower 3 (slowest (s + 300 * (Fintype.card κ + 1)))
  have tg : D ∘ y ∈ relationTangentSpace B y :=
    D.comp_mem_relationTangentSpace (empty_subset _) y
  have vne := (ne_zero_iff (dot_terms (D ∘ y) a)).mp nonzero
  filter_upwards [bound,vne,L.eventually_pos,tangent_terms tg,
    L.2.eventually_ge_atTop (B * degreeDiscrError ℚ B)] with i sizes ne hi tan large
  have rank : finrank ℚ (relationTangentSpace g (point y i)) ≤ Fintype.card κ :=
    (Submodule.finrank_le _).trans_eq (finrank_pi ℚ)
  have up (j : κ) : absLogHeight₁ (point y i j) ≤ (slowest s : ℝ) * L.1 i :=
    (sizes j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hi.le)
  have span := Vojta.relationTangentSpace_le_span_isShort
    (𝓈 := slowest) (s := s) rank hc up hg (le_refl B) large tan
  have sp : 0 < (slowest s : ℝ) := by exact_mod_cast slowest.one_le s
  have le : L.1 i / (slowest s : ℝ) ≤ ε * L.1 i := by
    rw [div_le_iff₀ sp]
    have pr : 1 ≤ (slowest s : ℝ) * ε := (div_le_iff₀ pos).mp he
    nlinarith [mul_le_mul_of_nonneg_right pr hi.le]
  let φ : (κ → ℚ) →ₗ[ℚ] ℚ := ∑ j, point a i j • (LinearMap.proj j)
  have form (w : κ → ℚ) : φ w = ∑ j, w j * point a i j := by
    simp [φ,LinearMap.sum_apply,mul_comm]
  by_contra! all
  have ker : Submodule.span ℚ {w ∈ relationTangentSpace g (point y i) |
      IsShort (point y i) (L.1 i / (slowest s : ℝ)) w} ≤ φ.ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨hw,short⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,form]
    exact all w hw (short.mono le)
  exact ne ((form _).symm.trans (ker span))

private theorem sees_short (D : Derivation k (Hyperrat L) (Hyperrat L))
    (a : κ → Hyperrat L) (nonzero : (∑ j, D (y j) * a j) ≠ 0) {g : ℕ} (pos : 0 < g) :
    ∃ v ∈ relationTangentSpace g y, ShortAt y v ∧ (∑ j, v j * a j) ≠ 0 := by
  obtain ⟨ε,little,terms⟩ := L.exists_isLittleO (P := fun i r =>
    ∃ w ∈ relationTangentSpace g (point y i), IsShort (point y i) (r * L.1 i) w ∧
      (∑ j, w j * point a i j) ≠ 0) (fun _ ep _ => sees_term D a nonzero g ep)
  rw [Filter.skolem] at terms
  obtain ⟨w,terms⟩ := terms
  have slow : ∀ᶠ i in U,
      IsSlowLogTangent g ∅ (fun _ => -(ε i * L.1 i)) (point y i) (w i) :=
    terms.mono fun _ h => h.2.1.isSlowLogTangent h.1 pos
  choose v rep div using fun j =>
    exists_germ_isDivisibleLikeDeriv slow j little.isBigO.neg_left
  let c : Empty → Hyperrat L := Empty.elim
  have tangent : v ∈ relationTangentSpace g y := by
    have ht : v ∈ relationTangentSpace g y (range c) :=
      mem_relationTangentSpace_of_eventually rep
        (terms.mono fun i hi => by
          have emp : range (point c i) = ∅ := by ext a; simp [range]
          rw [emp]
          exact hi.1)
    have emp : range c = ∅ := by ext a; simp [range]
    rwa [emp] at ht
  have equal : ∀ᶠ i in U, point v i = w i := by
    simp only [_root_.funext_iff,eventually_all]
    exact fun j => (term_eq (rep j)).symm
  refine ⟨v,tangent,⟨?_,div,?_⟩,?_⟩
  · intro j
    have grow := mul_growthRate_le (rep j) (coe_term (a := y j)) little
      (by norm_num : (0 : ℝ≥0) < 1)
      (slow.mono fun i hi => by simpa [point] using hi.le j)
    simpa using grow
  · filter_upwards [equal,slow] with i hi hs
    rw [hi]
    exact hs.mem_lattice
  apply (ne_zero_iff (dot_terms v a)).mpr
  filter_upwards [terms,equal] with i ht he
  rw [he]
  exact ht.2.2

/-- Before the low coefficients are fixed, short vectors that obey
a prescribed finite set of equations span every relative velocity. -/
theorem short_span (D : Derivation k (Hyperrat L) (Hyperrat L))
    (y : κ → Hyperrat L) {g : ℕ} (pos : 0 < g) :
    D ∘ y ∈ Submodule.span (Hyperrat L) {u ∈ relationTangentSpace g y | ShortAt y u} := by
  by_contra gap
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem gap
  obtain ⟨a,eq⟩ := linear_coefficients f
  rw [eq] at ne
  obtain ⟨v,hv,short,yes⟩ := sees_short D (y := y) a ne pos
  exact yes ((eq v).symm.trans (ker (Submodule.subset_span ⟨hv,short⟩)))

/-- On any given finite tuple, the restrictions of relative
derivations satisfying the arithmetic bounds span the restrictions
of all relative derivations. The base can be any subfield of the low field. -/
theorem relative_short_span (hk : k ≤ smallHeightField L)
    (D : Derivation k (Hyperrat L) (Hyperrat L))
    (y : κ → Hyperrat L) :
    D ∘ y ∈ Submodule.span (Hyperrat L)
      {v | ShortAt y v ∧ ∃ δ : Derivation k (Hyperrat L) (Hyperrat L),
        δ ∘ y = v} := by
  classical
  have gen : IntermediateField.adjoin ℚ (k : Set (Hyperrat L)) = k :=
    le_antisymm (IntermediateField.adjoin_le_iff.mpr (by exact Set.Subset.rfl))
      (fun _ h => IntermediateField.subset_adjoin _ _ h)
  obtain ⟨g,pos,C,low,lift⟩ :=
    Derivation.exists_comp_eq_of_mem_relationTangent gen y
  let c : C → Hyperrat L := (↑)
  let z := Sum.elim c y
  let I := Finset.univ.image (Sum.inl : C → C ⊕ κ)
  have scalar : ∀ j ∈ I, z j ∈ k := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    exact low a.2
  have fixed : ∀ j ∈ I, (D ∘ z) j = 0 := by
    intro j hj
    exact D.map_algebraMap ⟨z j,scalar j hj⟩
  have span := span_fixing (short_span D z pos) I (fun j hj => hk (scalar j hj)) fixed
  let proj := LinearMap.funLeft (Hyperrat L) (Hyperrat L) (Sum.inr : κ → C ⊕ κ)
  let W := Submodule.span (Hyperrat L)
    {v | ShortAt y v ∧ ∃ δ : Derivation k (Hyperrat L) (Hyperrat L),
      δ ∘ y = v}
  have keep : Submodule.span (Hyperrat L)
      {u | u ∈ relationTangentSpace g z ∧ ShortAt z u ∧ ∀ j ∈ I, u j = 0} ≤ W.comap proj := by
    apply Submodule.span_le.mpr
    rintro u ⟨tan,short,zero⟩
    have zero' : u ∘ Sum.inl = 0 := funext fun j =>
      zero _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    have tg : u ∘ Sum.inr ∈ relationTangentSpace g y (range c) :=
      comp_mem_relationTangentSpace_of_comp_eq_zero tan zero' Sum.inr
    have eq : range c = (C : Set (Hyperrat L)) := Subtype.range_coe
    rw [eq] at tg
    exact Submodule.subset_span ⟨short.restrict Sum.inr, lift _ tg⟩
  exact keep span

end ArithmeticLine
