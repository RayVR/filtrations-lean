import Lib.CatZero.Gradient

/-!
# A gradient from a closed epigraph

The cost can take the value infinity. Only the finite upper
bounds enter the epigraph. Strong convexity controls the first
coordinate of a minimizing sequence. Its costs then converge,
so closedness of the epigraph suffices.
-/

noncomputable section
open CatZeroCone Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

private theorem epigraph_best {X : Type*} [CatZeroCone X] (E : X → ℝ → Prop)
    (closed : IsClosed {p : X × ℝ | E p.1 p.2}) (zero : E 0 0)
    (scale : ∀ (x : X) a (s : ℝ≥0), E x a → E (s • x) (s*a))
    (add : ∀ (x y : X) a b, E x a → E y b → E (x ∔ y) (a+b))
    {C : ℝ} (bound : ∀ x a, E x a → -a ≤ C * ‖x‖) :
    ∃ (p : X) (a : ℝ), E p a ∧
      ∀ {y : X} {b : ℝ}, E y b → ‖p‖^2 + 2*a + dist p y^2 ≤ ‖y‖^2 + 2*b := by
  let K := {p : X × ℝ | E p.1 p.2}
  let f (p : X × ℝ) := ‖p.1‖^2 + 2*p.2
  have lower : BddBelow (f '' K) := by
    refine ⟨-C^2,forall_mem_image.mpr fun p hp => ?_⟩
    unfold f
    linarith only [bound _ _ hp,two_mul_le_add_sq C ‖p.1‖]
  let r := sInf (f '' K)
  have least {p : X × ℝ} (hp : p ∈ K) : r ≤ f p :=
    csInf_le lower (mem_image_of_mem _ hp)
  have strong {p q : X × ℝ} (hp : p ∈ K) (hq : q ∈ K)
      (s t : ℝ≥0) (one : s+t=1) :
      r ≤ s*f p + t*f q - s*t*dist p.1 q.1^2 := by
    have m := least (p := (s • p.1 ∔ t • q.1, s*p.2 + t*q.2))
      (add _ _ _ _ (scale _ _ s hp) (scale _ _ t hq))
    simp only [f,norm_def,dist_comm _ (0:X)] at m ⊢
    exact m.trans (by grw [dist_combination_sq_le one]; linarith)
  let e (p : X × ℝ) := √(f p - r)
  have eq {p : X × ℝ} (hp : p ∈ K) : e p ^ 2 = f p - r := Real.sq_sqrt (sub_nonneg.mpr (least hp))
  have near {p q : X × ℝ} (hp : p ∈ K) (hq : q ∈ K) :
      dist p.1 q.1 ≤ e p + e q := by
    have cross : (dist p.1 q.1 ^ 2 - e p ^ 2 - e q ^ 2)/2 ≤ e q * e p := by
      refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
      have sum : (1+t)⁻¹ + t*(1+t)⁻¹ = 1 := by field
      have middle := strong hp hq _ _ sum
      push_cast at middle
      field_simp at middle
      rw [mul_pow,eq hp,eq hq]
      linarith
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have nonempty : K.Nonempty := ⟨(0,0),zero⟩
  obtain ⟨v,_,lim,vals⟩ := exists_seq_tendsto_sInf (nonempty.image f) lower
  choose u mem same using vals
  have small : Tendsto (e ∘ u) atTop (𝓝 0) := by
    simpa [e,r,Function.comp_def,same] using (lim.sub_const r).sqrt
  have cauchy : CauchySeq (fun n => (u n).1) := cauchySeq_iff_tendsto_dist_atTop_0.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => near (mem _) (mem _))
      (by simpa [← prod_atTop_atTop_eq] using (small.comp tendsto_fst).add (small.comp tendsto_snd)))
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete cauchy
  let a := (r-‖p‖^2)/2
  have cost : Tendsto (fun n => (u n).2) atTop (𝓝 a) := by
    have lm : Tendsto (fun n => ‖(u n).1‖) atTop (𝓝 ‖p‖) := hp.dist (tendsto_const_nhds (x := (0:X)))
    refine ((lim.sub (lm.pow 2)).div_const 2).congr fun n => ?_
    rw [← same n]
    simp only [f]
    ring
  have inside : (p,a) ∈ K := closed.mem_of_tendsto (hp.prodMk_nhds cost) (.of_forall mem)
  have best {y : X} {b : ℝ} (h : E y b) :
      ‖p‖^2 + 2*a + dist p y^2 ≤ ‖y‖^2 + 2*b := by
    have hit : f (p,a) = r := by simp only [f,a]; ring
    have m := near (q := (y,b)) inside h
    have z : e (p,a) = 0 := by simp [e,hit]
    rw [z,zero_add] at m
    have u' := pow_le_pow_left₀ dist_nonneg m 2
    rw [eq (p := (y,b)) h,← hit] at u'
    change dist p y ^ 2 ≤ (‖y‖^2 + 2*b) - (‖p‖^2 + 2*a) at u'
    linarith
  exact ⟨p,a,inside,best⟩

theorem epigraph_gradient {X : Type*} [CatZeroCone X] (E : X → ℝ → Prop)
    (closed : IsClosed {p : X × ℝ | E p.1 p.2}) (zero : E 0 0)
    (scale : ∀ (x : X) a (s : ℝ≥0), E x a → E (s • x) (s*a))
    (add : ∀ (x y : X) a b, E x a → E y b → E (x ∔ y) (a+b))
    {C : ℝ} (bound : ∀ x a, E x a → -a ≤ C * ‖x‖) :
    ∃ p : X, E p (-‖p‖^2) ∧ ∀ y b, E y b → -b ≤ ⟪p,y⟫ := by
  obtain ⟨p,a,inside,best⟩ := epigraph_best E closed zero scale add bound
  have support (y : X) (b : ℝ) (h : E y b) : -b ≤ ⟪p,y⟫ := by
    have m := best (add p y a b inside h)
    rw [dist_self_coneAdd,norm_coneAdd_sq] at m
    linarith
  have exactness : a = -‖p‖^2 := by
    have h := support p a inside
    rw [inner_self] at h
    have g := best zero
    rw [← norm_def,CatZeroCone.norm_zero] at g
    linarith
  exact ⟨p,exactness ▸ (show E p a from inside),support⟩

end HeightGeometry
