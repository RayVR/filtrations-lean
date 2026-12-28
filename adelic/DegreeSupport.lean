import BundleSupport
import BoundedShift

/-!
# The support set of a sequence of degrees

At each stage prescribe a real degree on the admissible members
of a ranked lattice. The mean is fixed by the degree of the
whole space. Every admissible member must satisfy the same
inequality, up to an error that tends to zero.

The set is closed and convex. Its point of least norm, when
the set is nonempty, has no singular part.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration JetGeometry
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry
open Layers

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : V)

/-- The upper bounds on degrees given by pairings with one flag. -/
def degreeSupport (D : Set L) (g : ℕ → L → ℝ) : Set V :=
  {p | Tendsto (fun k => g k ⊤) U (𝓝 p.mean) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A ∈ D, g k A ≤ ⟪indicator A,p.out k⟫ + ε}

variable {D : Set L} {g : ℕ → L → ℝ} (inh : D.Nonempty)

include inh in
theorem degreeSupport_iff (p : V) :
    p ∈ degreeSupport D g ↔ Tendsto (fun k => g k ⊤) U (𝓝 p.mean) ∧
      ∀ S : ℕ → L, (∀ k, S k ∈ D) → ∀ c : ℝ, (∀ᶠ k in U, c ≤ g k (S k)) → c ≤ ⟪pt(S),p⟫ := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h S ok c low
    have lim := (rep_indicator S).tendsto_inner p.represents_out
    apply le_of_forall_pos_le_add
    intro ε pos
    apply ge_of_tendsto (lim.add_const ε)
    filter_upwards [low,h ε pos] with k hk up
    exact hk.trans (up _ (ok k))
  intro h ε pos
  by_contra bad
  obtain ⟨A,mem⟩ := inh
  have pick (k : ℕ) : ∃ B ∈ D,
      (¬ (∀ C ∈ D, g k C ≤ ⟪indicator C,p.out k⟫ + ε) → ⟪indicator B,p.out k⟫ + ε < g k B) := by
    by_cases good : ∀ C ∈ D, g k C ≤ ⟪indicator C,p.out k⟫ + ε
    · exact ⟨A,mem,fun z => (z good).elim⟩
    push Not at good
    obtain ⟨B,hB,lt⟩ := good
    exact ⟨B,hB,fun _ => lt⟩
  choose S ok fails using pick
  let c := ⟪pt(S),p⟫ + ε/2
  have lt : ⟪pt(S),p⟫ < c := lt_add_of_pos_right _ (half_pos pos)
  refine lt.not_ge (h S ok c ?_)
  have lim := (rep_indicator S).tendsto_inner p.represents_out
  have near := lim.eventually_const_lt (show c-ε < ⟪pt(S),p⟫ by unfold c; linarith)
  filter_upwards [Ultrafilter.eventually_not.mpr bad,near] with k fail hk
  exact (sub_lt_iff_lt_add.mp hk).le.trans (fails k fail).le

include inh in
theorem bounded_support (p : V) : boundedPart p ∈ degreeSupport D g ↔ p ∈ degreeSupport D g := by
  rw [degreeSupport_iff inh,degreeSupport_iff inh,mean_boundedPart]
  simp_rw [← boundedPart_pairing p _ (projected_indicator _)]

include inh in
theorem closed_degreeSupport (g : ℕ → L → ℝ) : IsClosed (degreeSupport D g) := by
  by_cases h : (degreeSupport D g).Nonempty
  · obtain ⟨p,hp⟩ := h
    have ht := hp.1
    rw [← closure_subset_iff_isClosed]
    intro u hu
    rw [degreeSupport_iff inh]
    have eq : u.mean = p.mean := by
      have cl : IsClosed {x : V | x.mean = p.mean} :=
        isClosed_eq (by unfold Ultralimit.mean; fun_prop) continuous_const
      exact closure_minimal (fun x (hx : x ∈ degreeSupport D g) => tendsto_nhds_unique hx.1 ht) cl hu
    refine ⟨eq.symm ▸ ht,fun S ok c lb => ?_⟩
    have cl : IsClosed {x : V | c ≤ ⟪pt(S),x⟫} := isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (fun x hx => ((degreeSupport_iff inh x).mp hx).2 S ok c lb) cl hu
  exact (Set.not_nonempty_iff_eq_empty.mp h).symm ▸ isClosed_empty

theorem weighted_mean (x y : V) (a b : ℝ≥0) :
    (a • x ∔ b • y).mean = a*x.mean + b*y.mean := by
  have pair := (x.represents_out.smul a).coneAdd (y.represents_out.smul b)
  refine tendsto_nhds_unique pair.tendsto_mean ?_
  simpa only [RealFiltration.mean_coneAdd,RealFiltration.mean_smul] using!
    (x.represents_out.tendsto_mean.const_mul (a:ℝ)).add (y.represents_out.tendsto_mean.const_mul (b:ℝ))

include inh in
theorem convex_degreeSupport (g : ℕ → L → ℝ) : CatZeroCone.IsConvex (degreeSupport D g) := by
  intro x hx y hy a b sum
  rw [degreeSupport_iff inh] at hx hy ⊢
  have one : (a:ℝ)+b=1 := by exact_mod_cast sum
  have me := tendsto_nhds_unique hx.1 hy.1
  rw [weighted_mean,me,← add_mul,one,one_mul]
  refine ⟨hy.1,fun S ok c low => ?_⟩
  refine le_trans ?_ (inner_add_inner_le ..)
  rw [CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right]
  have bound := add_le_add (mul_le_mul_of_nonneg_left (hx.2 S ok c low) a.coe_nonneg)
    (mul_le_mul_of_nonneg_left (hy.2 S ok c low) b.coe_nonneg)
  simpa only [← add_mul,one,one_mul] using bound


include inh in
theorem support_minimum (ne : (degreeSupport D g).Nonempty) :
    ∃ p ∈ degreeSupport D g, boundedPart p = p ∧
      ∀ z ∈ degreeSupport D g, ‖p‖^2 + dist p z^2 ≤ ‖z‖^2 := by
  obtain ⟨p,hp,least⟩ := (convex_degreeSupport inh g).exists_nearest
    (closed_degreeSupport inh g) ne 0
  have bound (z : V) (h : z ∈ degreeSupport D g) :
      ‖p‖^2 + dist p z^2 ≤ ‖z‖^2 := by
    simpa only [dist_comm (0:V),← CatZeroCone.norm_def] using least z h
  refine ⟨p,hp,?_,bound⟩
  have cut := bound _ ((bounded_support inh p).mpr hp)
  have py := boundedPart_pythagoras p 0 (boundedPart_zero (L := L))
  rw [← CatZeroCone.norm_def,← CatZeroCone.norm_def] at py
  rw [dist_comm] at cut
  apply dist_le_zero.mp
  nlinarith only [cut,py,dist_comm (boundedPart p) p]

theorem unique_minimum {Y : Type*} [CatZeroCone Y] {S : Set Y} {p : Y} (hp : p ∈ S)
    (least : ∀ z ∈ S, ‖p‖^2 + dist p z^2 ≤ ‖z‖^2) (x : Y) :
    x = p ↔ x ∈ S ∧ ∀ z ∈ S, ‖x‖^2 ≤ ‖z‖^2 := by
  constructor
  · rintro rfl
    exact ⟨hp,fun z hz => (le_add_of_nonneg_right (sq_nonneg _)).trans (least z hz)⟩
  rintro ⟨hx,short⟩
  have d : dist p x ≤ 0 := by nlinarith only [least x hx,short p hp]
  exact (dist_le_zero.mp d).symm

end HeightGeometry
