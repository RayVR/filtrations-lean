import DegreeWitness

/-!
# Exchange and addition before closure

Replace a pair by its meet and join. Opposite shifts then halve
the width of the pair. The sum stays fixed at every stage.
Only the total degree of the pair needs a lower bound.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ}
  {p : Ultrapower (RealFiltration L)}
  {x y : RealFiltration L} {R : ℝ} {w v : ℕ → RealFiltration L}

namespace Degree

private theorem half_width (pos : 0 ≤ R) (l : x ≤ y.shift R) (h : y ≤ x.shift R) :
    let u := (x ⊓ y).shift (R/4)
    let v := (x ⊔ y).shift (-(R/4))
    u ∔ v = x ∔ y ∧ u ≤ v.shift (R/2) ∧ v ≤ u.shift (R/2) := by
  refine ⟨?_,fun t => ?_,fun t => ?_⟩
  · rw [shift_coneAdd_shift,add_neg_cancel,RealFiltration.shift_zero,inf_coneAdd_sup]
  · rw [step_shift,step_shift,step_shift,step_inf,step_sup]
    rw [show t-R/2- -(R/4) = t-R/4 by ring]
    exact inf_le_sup
  rw [step_shift,step_sup,step_shift,step_shift,step_inf]
  have eq : t-R/2-R/4 = t- -(R/4)-R := by ring
  rw [eq]
  exact sup_le (le_inf (x.antitone_step (sub_le_self _ pos)) (l _))
    (le_inf (h _) (y.antitone_step (sub_le_self _ pos)))

private theorem close (pos : 0 ≤ R) (l : x ≤ y.shift R) (h : y ≤ x.shift R) :
    dist x y ≤ 2*R*√(val (⊤ : L)) := by
  have part (u v : RealFiltration L) (le : u ≤ v.shift R) :
      dist u (u ⊓ v) ≤ R*√(val (⊤ : L)) := by
    have step := IsSortingLattice.dist_inf_le u u (v.shift R) v
    rw [inf_eq_left.mpr le,dist_self,zero_add,← coneAdd_const,coneAdd_comm,dist_coneAdd_self,
      norm_const,abs_of_nonneg pos] at step
    exact step
  have b := part y x h
  rw [inf_comm,dist_comm] at b
  linarith only [part x y l,b,dist_triangle x (x ⊓ y) y]

variable (meet : ∀ A ∈ D, ∀ B ∈ D, A ⊓ B ∈ D)
  (join : ∀ A ∈ D, ∀ B ∈ D, A ⊔ B ∈ D) (law : Exchange D g)

include meet join law in
private theorem balance (hw : Test D w) (hv : Test D v) (pos : 0 ≤ R)
    (l : ∀ k, w k ≤ (v k).shift R) (h : ∀ k, v k ≤ (w k).shift R)
    (cost : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, b ≤ lovasz (g k) (w k) + lovasz (g k) (v k) + ε)
    (n : ℕ) :
    ∃ z u : ℕ → RealFiltration L, Test D z ∧ Test D u ∧
      (∀ k, z k ∔ u k = w k ∔ v k) ∧
      (∀ k, dist (z k) (u k) ≤ 2*R*(1/2:ℝ)^n*√(val (⊤ : L))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, b ≤ lovasz (g k) (z k) + lovasz (g k) (u k) + ε := by
  induction n generalizing w v R with
  | zero =>
    exact ⟨w,v,hw,hv,fun _ => rfl,fun k => by simpa using close pos (l k) (h k),cost⟩
  | succ n ih =>
    let f k := (w k ⊓ v k).shift (R/4)
    let j k := (w k ⊔ v k).shift (-(R/4))
    have le (k : ℕ) := half_width pos (l k) (h k)
    have hf := hw.inf hv meet
    have hj := hw.sup hv join
    have co (ε : ℝ) (he : 0 < ε) :
        ∀ᶠ k in U, b ≤ lovasz (g k) (f k) + lovasz (g k) (j k) + ε := by
      obtain ⟨r,pw,bw,bv⟩ := hw.common hv
      filter_upwards [cost _ (half_pos he),
        law.flags pw bw bv hw.finite hv.finite hw.steps hv.steps (half_pos he)] with k low ex
      unfold f j
      rw [lovasz_shift _ ((hf.finite k).integrable_sub _),
        lovasz_shift _ ((hj.finite k).integrable_sub _)]
      linarith only [low,ex]
    obtain ⟨z,u,hz,hu,eq,bd,good⟩ := ih (hf.shift _) (hj.shift _) (show 0 ≤ R/2 by positivity)
      (fun k => (le k).2.1) (fun k => (le k).2.2) co
    refine ⟨z,u,hz,hu,fun k => (eq k).trans (le k).1,fun k => ?_,good⟩
    rw [pow_succ]
    linarith only [bd k]

theorem Test.represents (hw : Test D w) : Represents w (ofFamily U w) := by
  obtain ⟨R,pos,bd⟩ := hw.bound
  exact ⟨isBoundedUnder_of_eventually_le (.of_forall fun k => (bd k).norm_le pos),rfl⟩

theorem Test.width (hw : Test D w) (hv : Test D v) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ k, w k ≤ (v k).shift R) ∧ ∀ k, v k ≤ (w k).shift R := by
  obtain ⟨R,pos,bw,bv⟩ := hw.common hv
  have le {x y : RealFiltration L} (bx : x.IsBounded R) (by' : y.IsBounded R) :
      x ≤ y.shift (2*R) := by
    apply bx.2.trans
    rw [const_le_iff,step_shift]
    exact by'.top _ (by linarith)
  exact ⟨2*R,by positivity,fun k => le (bw k) (bv k),fun k => le (bv k) (bw k)⟩

include meet join law in
theorem add_pair (top : ⊤ ∈ D) (bot : ⊥ ∈ D) {a : ℝ} {q : V}
    (hp : (p,a) ∈ witnesses D g) (hq : (q,b) ∈ witnesses D g) :
    (p ∔ q,a+b) ∈ closure (witnesses D g) := by
  obtain ⟨w,rw,hw,cw⟩ := hp
  obtain ⟨v,rv,hv,cv⟩ := hq
  obtain ⟨R,pos,l,h⟩ := hw.width hv
  have low (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ k in U, -(a+b) ≤ lovasz (g k) (w k) + lovasz (g k) (v k) + ε := by
    filter_upwards [cw _ (half_pos he),cv _ (half_pos he)] with k x y
    linarith only [x,y]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have tend := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*R)).mul_const √(val (⊤ : L))
  rw [mul_zero,zero_mul] at tend
  obtain ⟨n,small⟩ := (tend.eventually_lt_const he).exists
  obtain ⟨z,u,hz,hu,eq,bd,both⟩ := balance meet join law hw hv pos l h low n
  let x := ofFamily U z
  let y := ofFamily U u
  have sum : x ∔ y = p ∔ q :=
    (hz.represents.coneAdd hu.represents).unique (rw.coneAdd rv) eq
  have near : dist x y < ε := lt_of_le_of_lt
    (le_of_tendsto (hz.represents.tendsto_dist hu.represents) (.of_forall bd)) small
  have twice {z : V} (ok : (z,(a+b)/2) ∈ witnesses D g) (close : dist (p ∔ q) (z ∔ z) < ε) :
      ∃ t ∈ witnesses D g, dist (p ∔ q,a+b) t < ε := by
    have eq : z ∔ z = (2:ℝ≥0) • z := by
      simpa only [one_smul,one_add_one_eq_two] using smul_coneAdd_smul 1 1 z
    have mem := scale_mem top bot ok 2
    rw [← eq,NNReal.coe_two,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at mem
    exact ⟨_,mem,by simp only [Prod.dist_eq,max_lt_iff,dist_self,close,he,and_self]⟩
  have split : (∀ᶠ k in U, lovasz (g k) (u k) ≤ lovasz (g k) (z k)) ∨
      (∀ᶠ k in U, lovasz (g k) (z k) ≤ lovasz (g k) (u k)) :=
    Ultrafilter.eventually_or.mp (.of_forall fun k => le_total _ _)
  rcases split with l | r
  · refine twice (z := x) ⟨z,hz.represents,hz,fun δ hd => ?_⟩ ?_
    · filter_upwards [both _ hd,l] with k d e
      linarith only [hd,d,e]
    rw [← sum]
    exact (dist_coneAdd_coneAdd_le x y x x).trans_lt (by simpa [dist_comm y x] using near)
  refine twice (z := y) ⟨u,hu.represents,hu,fun δ hd => ?_⟩ ?_
  · filter_upwards [both _ hd,r] with k d e
    linarith only [hd,d,e]
  rw [← sum]
  exact (dist_coneAdd_coneAdd_le x y y y).trans_lt (by simpa using near)

end Degree
end HeightGeometry
