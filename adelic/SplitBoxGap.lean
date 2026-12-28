import SplitPrice
import SplitRows

/-!
# Cost of moving one complement

Scaling A by n sends C to a subspace between C ∩ D
and C + D. Its negative box degree differs from
log n times dim(C / (C ∩ D)) by a bounded amount.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {X : AdelicModel F}
  {A C D S : X.M.Sub Unit}
open Tensor (mass)

variable (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)

include g h in
theorem interval_dimensions :
    dim (C ⊓ D) + dim (C ⊔ D) = 2 * dim C := by
  have left := val_sup_add_val_inf A C
  have right := val_sup_add_val_inf A D
  rw [g.sup_eq_top,g.inf_eq_bot] at left
  rw [h.sup_eq_top,h.inf_eq_bot] at right
  linarith only [left,right,val_sup_add_val_inf C D]

include g h in
theorem interval_width (diff : C ≠ D) : 0 < dim C - dim (C ⊓ D) := by
  apply sub_pos.mpr
  refine (dim_mono inf_le_left).lt_of_ne fun eq => diff ?_
  have ranks := interval_dimensions h g
  have left := eq_of_le_of_val_le (inf_le_left : C ⊓ D ≤ C) eq.ge
  have right := eq_of_le_of_val_le (inf_le_right : C ⊓ D ≤ D)
    (by linarith only [eq,ranks,val_sup_add_val_inf C D])
  exact left.symm.trans right

include ha hc hd h in
theorem split_house_upper :
    ∃ B : ℝ, ∀ (u : 𝓞 F) (ne : (u : F) ≠ 0) (l : ℝ), 0 ≤ l → house (u : F) ≤ Real.exp l →
      let Y := (splitScale h (u : F) ne).app C
      IsDefinableFrom X.steps Y ∧
      -X.boxDeg 0 Y ≤ l * (dim C - dim (C ⊓ D)) + B := by
  let W := splitLift A D C
  have hw : IsDefinableFrom X.steps W := (ha.directSum hd).infComap _ hc
  obtain ⟨B,ub⟩ : ∃ B, ∀ S : X.M.Sub (Unit ⊕ Unit), X.boxDeg 0 S ≤ B :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  refine ⟨B + 2 - X.boxDeg 0 W - X.boxDeg 0 (C ⊓ D),?_⟩
  intro u ne l pos small Y
  let p := scaleRow u
  have image : W.map (p.mapAlgebraMap F) = Y := by
    rw [show p = scaleRow u from rfl,scaleRow_algebra]
    exact splitLift_scaled h ne C
  refine ⟨image ▸ hw.map _,?_⟩
  have size : mass (p ()) ≤ (l + 1).exp := by
    have eq : mass (p ()) = house (u : F) + 1 := by
      have one : house (1 : F) = 1 := by
        simpa only [Int.cast_one,abs_one] using house_intCast (K := F) (1:ℤ)
      simp [p,scaleRow,mass,one]
    rw [eq,Real.exp_add]
    linarith only [small,Real.one_le_exp pos,
      mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos l).le]
  have law := row_bound X hw (hc.inf hd) size
  rw [Sub.mapSup_eq,image,sup_eq_left.mpr (splitScale_interval h ne).1,
    show dim Y = dim C from Reduction.dim_app _ _] at law
  have cap : dim C ≤ 1 := by simpa using dim_mono (le_top (a := C))
  linarith only [law,ub (W.infComap (p.mapAlgebraMap F) (C ⊓ D)),cap,
    CompleteMetricLattice.val_nonneg (C ⊓ D)]

include ha hc hd h in
theorem split_upper :
    ∃ B : ℝ, ∀ (n : ℕ) (hn : 0 < n),
      let Y := (splitScale h (n : F) (Nat.cast_ne_zero.mpr hn.ne')).app C
      IsDefinableFrom X.steps Y ∧
      -X.boxDeg 0 Y ≤ Real.log n * (dim C - dim (C ⊓ D)) + B := by
  obtain ⟨B,cost⟩ := split_house_upper ha hc hd h
  refine ⟨B,fun n hn => ?_⟩
  have nz : ((n : 𝓞 F) : F) ≠ 0 := by simp [hn.ne']
  have size : house ((n : 𝓞 F) : F) ≤ Real.exp (Real.log n) := by
    rw [Real.exp_log (by positivity)]
    simp [house_le_iff_forall_embedding]
  simpa using cost n nz (Real.log n) (Real.log_natCast_nonneg n) size

include ha hc hd h g in
theorem split_box_gap :
    ∃ B : ℝ, ∀ (n : ℕ) (hn : 0 < n),
      let Y := (splitScale h (n : F) (Nat.cast_ne_zero.mpr hn.ne')).app C
      |-X.boxDeg 0 Y - Real.log n * (dim C - dim (C ⊓ D))| ≤ B := by
  obtain ⟨B,lower⟩ := split_price ha hc hd h g
  obtain ⟨E,upper⟩ := split_upper ha hc hd h
  refine ⟨max B E,?_⟩
  intro n hn Y
  obtain ⟨hy,hi⟩ := upper n hn
  have lo := lower n hn Y hy
  obtain ⟨l,r⟩ := splitScale_interval (C := C) h (show (n:F) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')
  change C ⊓ D ≤ Y at l
  change Y ≤ C ⊔ D at r
  change X.boxDeg 0 Y + Real.log n *
    (2 * dim (Y ⊓ Y) - dim ((C ⊓ D) ⊓ Y) - dim ((C ⊔ D) ⊓ Y)) ≤ B at lo
  rw [inf_idem,inf_eq_left.mpr l,inf_eq_right.mpr r,
    show dim Y = dim C from Reduction.dim_app _ _] at lo
  exact abs_le.mpr ⟨by linarith only [lo,le_max_left B E],by linarith only [hi,le_max_right B E]⟩

end JetGeometry
