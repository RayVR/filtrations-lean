import TripleProfile
import ThreeMarks
import MarkedHeight

/-!
# One triple of weights separates all projective coordinates

The auxiliary pencil has orthogonal values. A fibre of the
marked filtration cannot have a large inner product with two
of them at once. Uniform separation persists under a small
change of the three weights.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
  {A : FiltrationCone F}

local notation "T" => Option (Fin 2)
local notation "D" => Real.log (3/2)

private theorem triple_distance (Ω h : LimitBundleFiltration A)
    (size : ‖Ω‖^2 = D)
    (orth : ∀ s t, s ≠ t → ⟪Ω.fibre s,Ω.fibre t⟫ = 0)
    (norm : ‖h‖^2 = (25/4) * D) (pair : ⟪Ω,h⟫ = 2 * D)
    (s t : OnePoint F) (ne : s ≠ t) :
    7/16 * Real.sqrt D ≤ dist (h.fibre s) (h.fibre t) := by
  have pos : 0 < ‖Ω‖ := by
    have log := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
    nlinarith [norm_nonneg Ω]
  have lower (p : OnePoint F) : 2 * D ≤ ⟪Ω.fibre p,h.fibre p⟫ := by
    rw [← pair,fibre_eq_limitFibre,fibre_eq_limitFibre]
    exact inner_le_inner_limitFibre ..
  have upper : ⟪Ω.fibre s,h.fibre s⟫ + ⟪Ω.fibre t,h.fibre s⟫ ≤ (57/16) * D := by
    rw [CatZeroCone.inner_comm,CatZeroCone.inner_comm (Ω.fibre t)]
    refine (inner_add_inner_le ..).trans ((inner_le_norm_mul_norm ..).trans ?_)
    rw [norm_fibre]
    have sum := norm_coneAdd_sq (Ω.fibre s) (Ω.fibre t)
    rw [orth s t ne,norm_fibre,norm_fibre,size] at sum
    nlinarith only [sum,norm,sq_nonneg (‖h‖ - 2 * ‖Ω.fibre s ∔ Ω.fibre t‖)]
  have diff := inner_sub_inner_le (Ω.fibre t) (h.fibre t) (h.fibre s)
  rw [norm_fibre,dist_comm] at diff
  rw [← size,Real.sqrt_sq pos.le]
  apply le_of_mul_le_mul_left _ pos
  linarith only [lower s,lower t,upper,diff,size]

private theorem standard_three (F : Type) [Field F] [NumberField F] :
    ∃ μ : T ↪ OnePoint F, ∀ i, μ i =
      (i.elim .infty (fun j => ↑(![0,1] j : 𝓞 F)) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
  obtain ⟨p,pn,pz,po⟩ := standard_frame F
  refine ⟨p,?_⟩
  rintro (_|i)
  · exact pn
  fin_cases i <;> simp [pz,po]

/-- The three weights work for every ordered triple. -/
theorem centered_triple (A : FiltrationCone F) :
    ∃ z : T → A, (∀ i, IsCentered (z i)) ∧
      ∀ (ν : T ↪ OnePoint F) (s t : OnePoint F), s ≠ t →
        7/16 * Real.sqrt D ≤ dist ((hnFiltration ν z).fibre s) ((hnFiltration ν z).fibre t) := by
  classical
  obtain ⟨μ,int⟩ := standard_three F
  obtain ⟨z,Ω,cent,size,orth,norm,pair⟩ := three_mark_curve A ![0,1] μ int
  refine ⟨z,cent,fun ν s t ne => ?_⟩
  obtain ⟨g,eq⟩ := match_three ν μ
  rw [fibre_hnFiltration_mobius μ z s g eq,fibre_hnFiltration_mobius μ z t g eq]
  exact triple_distance Ω _ size orth norm pair _ _ ((MulAction.injective g).ne ne)

/-- A single finite-height approximation separates the whole line.
The bound is independent of the field and of the marks. -/
theorem finite_height_triple (A : FiltrationCone F) :
    ∃ z : T → A, (∀ i, ∃ b, HeightLE (z i) b) ∧
      ∀ (ν : T ↪ OnePoint F) (s t : OnePoint F), s ≠ t →
        7/32 * Real.sqrt D ≤ dist ((hnFiltration ν z).fibre s) ((hnFiltration ν z).fibre t) := by
  classical
  obtain ⟨μ,_⟩ := standard_three F
  obtain ⟨y,cent,gap⟩ := centered_triple A
  let S := Set.univ.pi (fun _ : T => {u : A | ∃ b, HeightLE u b})
  have mem : y ∈ closure S := mem_closure_pi.mpr fun i _ => by
    have := cent i
    exact centered_height_closure _
  have lim := map_mem_closure (f := hnFiltration μ) (t := hnFiltration μ '' S)
    (by fun_prop) mem (Set.mapsTo_image ..)
  have log := Real.log_pos (by norm_num : (1:ℝ) < 3/2)
  obtain ⟨_,⟨z,hz,rfl⟩,close⟩ := Metric.mem_closure_iff.mp lim (7/64 * Real.sqrt D)
    (by positivity)
  refine ⟨z,fun i => hz i trivial,fun ν s t ne => ?_⟩
  obtain ⟨g,eq⟩ := match_three ν μ
  rw [fibre_hnFiltration_mobius μ z s g eq,fibre_hnFiltration_mobius μ z t g eq]
  let h := hnFiltration μ y
  let k := hnFiltration μ z
  have d := gap μ (g • s) (g • t) ((MulAction.injective g).ne ne)
  have ds := dist_fibre_le h k (g • s)
  have dt := dist_fibre_le h k (g • t)
  rw [dist_comm] at dt
  change dist h k < _ at close
  linarith only [d,ds,dt,close,dist_triangle (h.fibre (g • s)) (k.fibre (g • s)) (h.fibre (g • t)),
    dist_triangle (k.fibre (g • s)) (k.fibre (g • t)) (h.fibre (g • t))]

end JetGeometry
