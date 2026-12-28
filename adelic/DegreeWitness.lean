import DegreeExchange

/-!
# Finite flags before closure

A test has a fixed bound on all jumps. Its degree can satisfy
a lower bound up to an error that tends to zero.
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

/-- A fixed bound on all jumps, with no bound on their number. -/
structure Test (D : Set L) (w : ℕ → RealFiltration L) : Prop where
  bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ k, (w k).IsBounded R
  finite : ∀ k, (w k).IsFinite
  steps : ∀ k, (w k).StepsIn D

theorem Test.common (hw : Test D w) (hv : Test D v) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ k, (w k).IsBounded R) ∧ ∀ k, (v k).IsBounded R := by
  obtain ⟨r,pos,bw⟩ := hw.bound
  obtain ⟨s,_,bv⟩ := hv.bound
  exact ⟨max r s,pos.trans (le_max_left ..),fun k => (bw k).mono (le_max_left ..),
    fun k => (bv k).mono (le_max_right ..)⟩

theorem Test.zero (top : ⊤ ∈ D) (bot : ⊥ ∈ D) : Test D (fun _ => 0) := by
  refine ⟨⟨0,le_rfl,fun _ => ?_⟩,fun _ => ?_,fun _ => stepsIn_zero top bot⟩
  · simp [RealFiltration.IsBounded,const_zero]
  exact (stepsIn_zero (L := L) (𝒟 := {⊤,⊥}) (by simp) (by simp)).isFinite (by simp)

theorem Test.indicators (top : ⊤ ∈ D) (bot : ⊥ ∈ D) {S : ℕ → L} (ok : ∀ k, S k ∈ D) :
    Test D (fun k => indicator (S k)) := by
  have step {A : L} {E : Set L} (t : ⊤ ∈ E) (b : ⊥ ∈ E) (a : A ∈ E) :
      (indicator A).StepsIn E := by
    intro r
    rw [step_indicator]
    split_ifs <;> assumption
  refine ⟨⟨1,by norm_num,fun k => ?_⟩,fun k => ?_,fun k => step top bot (ok k)⟩
  · constructor
    · rw [const_le_iff]
      norm_num [step_indicator]
    rw [le_const_iff]
    intro a h
    rw [step_indicator]
    split_ifs <;> first | rfl | linarith
  exact (step (A := S k) (E := {⊤,⊥,S k}) (by simp) (by simp) (by simp)).isFinite (by simp)

theorem Test.shift (hw : Test D w) (t : ℝ) : Test D (fun k => (w k).shift t) := by
  obtain ⟨R,pos,bd⟩ := hw.bound
  refine ⟨⟨R+|t|,by positivity,fun k => ?_⟩,fun k => (hw.finite k).shift t,
    fun k => (hw.steps k).shift t⟩
  constructor
  · rw [const_le_iff,step_shift]
    exact (bd k).top _ (by linarith [neg_le_abs t])
  rw [le_const_iff]
  intro a h
  rw [step_shift]
  exact (bd k).bot _ (by linarith [le_abs_self t])

theorem Test.inf (hw : Test D w) (hv : Test D v)
    (closed : ∀ A ∈ D, ∀ B ∈ D, A ⊓ B ∈ D) : Test D (fun k => w k ⊓ v k) := by
  obtain ⟨r,pos,l,h⟩ := hw.common hv
  exact ⟨⟨r,pos,fun k => ⟨le_inf (l k).1 (h k).1,inf_le_of_left_le (l k).2⟩⟩,
    fun k => finite_inf (hw.finite k) (hv.finite k),
    fun k t => by rw [step_inf]; exact closed _ (hw.steps k t) _ (hv.steps k t)⟩

theorem Test.sup (hw : Test D w) (hv : Test D v)
    (closed : ∀ A ∈ D, ∀ B ∈ D, A ⊔ B ∈ D) : Test D (fun k => w k ⊔ v k) := by
  obtain ⟨r,pos,l,h⟩ := hw.common hv
  exact ⟨⟨r,pos,fun k => ⟨le_sup_of_le_left (l k).1,sup_le (l k).2 (h k).2⟩⟩,
    fun k => finite_sup (hw.finite k) (hv.finite k),
    fun k t => by rw [step_sup]; exact closed _ (hw.steps k t) _ (hv.steps k t)⟩

/-- The cost is the negative degree. Take its upper bounds before closure. -/
def witnesses (D : Set L) (g : ℕ → L → ℝ) : Set (V × ℝ) :=
  {z | ∃ w, Represents w z.1 ∧ Test D w ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, -z.2 ≤ lovasz (g k) (w k) + ε}

theorem zero_mem (top : ⊤ ∈ D) (bot : ⊥ ∈ D) : (0,0) ∈ witnesses D g :=
  ⟨_,Represents.zero,.zero top bot,fun _ pos =>
    .of_forall fun _ => by simpa only [neg_zero,lovasz_zero,zero_add] using pos.le⟩

theorem scale_mem (top : ⊤ ∈ D) (bot : ⊥ ∈ D) {a : ℝ} (h : (p,a) ∈ witnesses D g)
    (s : ℝ≥0) : (s • p,s*a) ∈ witnesses D g := by
  obtain ⟨w,rep,hw,le⟩ := h
  obtain ⟨r,pos,bd⟩ := hw.bound
  refine ⟨_,rep.smul s,⟨⟨s*r,by positivity,fun k => (bd k).smul s⟩,
    fun k => (hw.finite k).smul s,fun k => (hw.steps k).smul top bot s⟩,fun ε he => ?_⟩
  let δ := ε/(s+1)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : δ*(s+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [le δ hd] with k hk
  rw [lovasz_smul]
  linarith only [eq,hd,mul_le_mul_of_nonneg_left hk s.coe_nonneg]

theorem flag_estimate (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (bound : FlagBound D g b)
    {a : ℝ} (h : (p,a) ∈ witnesses D g) : 2*(-a) - ‖p‖^2 ≤ b := by
  obtain ⟨w,rep,hw,le⟩ := h
  obtain ⟨r,_,bd⟩ := hw.bound
  obtain ⟨R,gt⟩ := exists_nat_gt r
  apply le_of_forall_pos_le_add
  intro ε pos
  have low : ∀ᶠ k in U, -a-ε/2 ≤ lovasz (g k) (w k) := by
    filter_upwards [le _ (half_pos pos)] with _ h
    exact sub_le_iff_le_add.mpr h
  have est := bound.evaluate top bot rep (fun k => (bd k).mono gt.le) hw.finite hw.steps
    (tendsto_const_nhds (x := -a-ε/2)) low
  linarith only [est]

end Degree
end HeightGeometry
