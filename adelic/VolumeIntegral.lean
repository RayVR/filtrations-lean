import ExactScale

/-!
# Integrate log volumes over the variance

The block identity is required even for matrices of deficient rank.
Extend the integral linearly to give values to those matrices.
For a surjection, convexity on a line gives continuity and a
bound on the support. There the extension has no effect.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)

theorem extend_integral (ρ : ProbabilityMeasure ℝ≥0) :
    ∃ L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ, ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ := by
  let D : Submodule ℝ (ℝ≥0 → ℝ) :=
    { carrier := {f | Integrable f ρ}
      zero_mem' := integrable_const (0:ℝ)
      add_mem' := fun hx hy => Integrable.add hx hy
      smul_mem' := fun c _ h => Integrable.const_mul h c }
  let M : D →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v, f.val v ∂ρ
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_const_mul c f.val }
  obtain ⟨L,h⟩ := M.exists_extend
  exact ⟨L,fun f k => LinearMap.congr_fun h ⟨f,k⟩⟩

include small in
theorem bounded_integral {f : ℝ≥0 → ℝ} (h : Continuous f) : Integrable f ρ := by
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ≥0) ≤ 1 from zero_le_one)) h.norm.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable ‖f x‖
    (small.mono fun _ e => m ⟨bot_le,e⟩)

def changeScale (v : ℝ≥0) (p : Label) : Label := (NNReal.sqrt v • p.1,p.2)

def path (s : J → Label) (v : ℝ≥0) : J → Label := changeScale v ∘ s

theorem path_frame (v : ℝ≥0) (g : LocalPerm) (x : V) :
    changeScale v (frame g x) = frame g ((NNReal.sqrt v:ℝ) • x.1,x.2) := by
  unfold changeScale frame
  rw [nnreal_smul_smul_ofCoeffs,NNReal.smul_def]

def line (x : J → V) (r : ℝ) (j : J) : V := (r • (x j).1,(x j).2)

omit [Fintype J] in
theorem path_frames (v : ℝ≥0) (g : J → LocalPerm) (x : J → V) :
    path (frames g x) v = frames g (line x (NNReal.sqrt v)) :=
  funext fun _ => path_frame _ _ _

omit [Fintype J] in
theorem interpolate (x : J → V) {a b : ℝ} (e : a+b=1) (u v : ℝ) :
    line x (a • u + b • v) = a • line x u + b • line x v := by
  funext i
  apply Prod.ext
  · simp only [line,Pi.add_apply,Prod.fst_add,Pi.smul_apply,Prod.smul_fst,
      smul_eq_mul,add_smul,mul_smul]
  change (x i).2 = a * (x i).2 + b * (x i).2
  rw [← add_mul,e,one_mul]

theorem volume_continuous (onto : Function.Surjective p.mulVec) :
    Continuous fun v => J₀.vol p (path s v) := by
  obtain ⟨g,x,rfl⟩ := exists_frames s
  have c : ConvexOn ℝ Set.univ (fun r : ℝ => J₀.vol p (frames g (line x r))) := by
    refine ⟨convex_univ,fun u _ v _ a b ha hb e => ?_⟩
    dsimp only
    rw [interpolate x e u v]
    exact (J₀.convexOn onto g).2 (Set.mem_univ _) (Set.mem_univ _) ha hb e
  simp_rw [path_frames]
  exact (continuousOn_univ.mp (c.continuousOn isOpen_univ)).comp
    (NNReal.continuous_coe.comp NNReal.continuous_sqrt)

include small in
theorem volume_integrable (onto : Function.Surjective p.mulVec) :
    Integrable (fun v => J₀.vol p (path s v)) ρ :=
  bounded_integral small (volume_continuous J₀ p s onto)

end HeightGeometry.Scales
