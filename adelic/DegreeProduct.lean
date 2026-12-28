import DegreeDivision

/-!
# The quotient degree is the sum of the two degrees

At each cutoff paste two representatives whose costs are
independently close to the two infima. The regular coordinate
is truncated and the singular coordinate is unchanged. Closedness
of the degree bound gives the exact sum in the limit.
-/

noncomputable section
open ParabolicBundle RankModule BundleFiltration LimitBundleFiltration WeightCone
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X]
  {Ω Ψ : LimitBundleFiltration X} {D E : ℝ}

private theorem paste_bound (left : Ω.DegreeLE D) (right : Ψ.DegreeLE E) (R : ℝ≥0) :
    DegreeLE (X := X) (Ω.truncate R ⊓ Ψ.shift R ⊔ Ψ.shift (-R)) (D+E) := by
  obtain ⟨x,b,hx,lim,cost⟩ := left
  obtain ⟨y,c,hy,t,price⟩ := right
  refine ⟨_,_,((hx.truncate R).inf (hy.shift R)).sup (hy.shift (-R)),lim.add t,fun k =>
    ⟨paste_steps (cost k).1 (price k).1 R,?_⟩⟩
  exact (div_le_div_of_nonneg_right (paste_degree (cost k).1 (price k).1 R)
    (scale X k).coe_nonneg).trans ((add_div ..).trans_le
      (add_le_add (cost k).2 (price k).2))

theorem paste_parts (x y : Ultrapower (RealFiltration (Subbundle M))) (R : ℝ≥0)
    (pure : boundedPart y = 0) :
    (x.truncate R ⊓ y.shift R ⊔ y.shift (-R)) = x.truncate R ∔ y := by
  let z := x.truncate R ⊓ y.shift R ⊔ y.shift (-R)
  have hi : z ≤ y.shift R := sup_le inf_le_right (shift_mono y (neg_le_self R.coe_nonneg))
  have lo : y.shift (-R) ≤ z := le_sup_right
  have a : boundedPart z = x.truncate R := by
    have fixed : boundedPart (x.truncate R) = x.truncate R := by
      simp only [Ultralimit.truncate,boundedPart_sup,boundedPart_inf,boundedPart_ofConst]
      exact truncate_boundedPart x R
    have b := x.smul_truncate_mem_Icc (ϱ := 1) (r := R) (R := R) (by simp)
    rw [one_smul] at b
    dsimp only [z]
    rw [boundedPart_sup,boundedPart_inf,boundedPart_shift,boundedPart_shift,pure,fixed,
      Ultralimit.shift,Ultralimit.shift,zero_coneAdd,zero_coneAdd,inf_eq_left.mpr b.2,
      sup_eq_left.mpr b.1]
  exact (parts_sum z).trans (by rw [a,singularPart_shift_bounds lo hi,singularPart_eq_self pure])

theorem degree_product_iff :
    Ω.DegreeLE D ↔ ∃ a : ℝ, DegreeLE (X := X) (boundedPart Ω) a ∧
      DegreeLE (X := X) (singularPart Ω) (D - a) := by
  refine ⟨parts_degree_bound,?_⟩
  rintro ⟨a,left,right⟩
  have lim : Tendsto (fun n : ℕ => Ω.truncate n ∔ singularPart Ω) atTop (𝓝 Ω) := by
    conv_rhs => rw [parts_sum Ω]
    exact (show Continuous (fun x : LimitBundleFiltration X => x ∔ singularPart Ω) by
      fun_prop).continuousAt.tendsto.comp (tendsto_boundedPart Ω)
  apply (isClosed_degreeLE X).mem_of_tendsto (lim.prodMk_nhds tendsto_const_nhds)
  refine Eventually.of_forall fun n => ?_
  have h := paste_bound left right n
  rw [paste_parts _ _ _ (boundedPart_singularPart Ω),truncate_boundedPart,
    show a + (D-a) = D by ring] at h
  exact h

theorem degree_product (finite : Ω.HasFiniteDegree) :
    HasFiniteDegree (X := X) (boundedPart Ω) ∧ HasFiniteDegree (X := X) (singularPart Ω) ∧
    Ω.degree = degree (X := X) (boundedPart Ω) + degree (X := X) (singularPart Ω) := by
  obtain ⟨a,lo,hi⟩ := parts_degree_bound finite.degreeLE
  have h₁ := (degreeLE_iff.mp lo).1
  have h₂ := (degreeLE_iff.mp hi).1
  refine ⟨h₁,h₂,le_antisymm ?_ (by linarith only [lo.degree_le,hi.degree_le])⟩
  refine (degree_product_iff.mpr ⟨_,h₁.degreeLE,?_⟩).degree_le
  rw [add_sub_cancel_left]
  exact h₂.degreeLE

end JetGeometry
