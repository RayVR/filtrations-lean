import RankVariation

/-!
# Recovery from intersection ranks

The probe S can change with the stage. Its only contribution
to the degree of A is a multiple of the rank of A ∩ S.
Only admissible probes are needed.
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

local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : V)

/-- A norm and one-sided derivatives, with no choice of a maximizing subobject. -/
def RankResponse (D : Set L) (g : ℕ → L → ℝ) (y : V) : Prop :=
  ‖y‖^2 = rankValue D g ∧
    ∀ S : ℕ → L, (∀ k, S k ∈ D) →
      Tendsto (fun s : ℝ =>
        (rankValue D (fun k A => g k A + s * val (A ⊓ S k)) - rankValue D g) / (2*s))
        (𝓝[>] 0) (𝓝 ⟪pt(S),y⟫)

theorem rank_response (inh : D.Nonempty) (mem : p ∈ degreeSupport D g)
    (bot : ∀ k, g k ⊥ = 0) (sharp : ∀ b : ℝ, FlagBound D g b → ‖p‖^2 ≤ b) :
    RankResponse D g p := by
  refine ⟨(rank_value_eq mem bot sharp).symm, fun S _ => ?_⟩
  have tilt (s : ℝ) : perturb g (fun k => indicator (S k)) s =
      (fun k A => g k A + s * val (A ⊓ S k)) := by
    funext k A
    rw [perturb,inner_indicator_indicator]
  simpa only [tilt,CatZeroCone.inner_comm p] using!
    rank_derivative inh mem bot sharp (Layers.rep_indicator S)

theorem rank_recovery (top : ⊤ ∈ D) (mem : p ∈ degreeSupport D g)
    (bot : ∀ k, g k ⊥ = 0) (sharp : ∀ b : ℝ, FlagBound D g b → ‖p‖^2 ≤ b)
    (y : V) : y = p ↔ RankResponse D g y := by
  have inh : D.Nonempty := ⟨⊤,top⟩
  have rp := rank_response inh mem bot sharp
  refine ⟨fun eq => eq.symm ▸ rp, fun ry => ?_⟩
  have eq (S : ℕ → L) (ok : ∀ k, S k ∈ D) : ⟪pt(S),p⟫ = ⟪pt(S),y⟫ :=
    tendsto_nhds_unique (rp.2 S ok) (ry.2 S ok)
  let T : ℕ → L := fun _ => ⊤
  have onTop (q : V) : ⟪pt(T),q⟫ = q.mean := by
    apply tendsto_nhds_unique ((Layers.rep_indicator T).tendsto_inner q.represents_out)
    simpa only [T,inner_indicator_top] using! q.represents_out.tendsto_mean
  have mean : p.mean = y.mean := (onTop p).symm.trans ((eq T (fun _ => top)).trans (onTop y))
  have yp : y ∈ degreeSupport D g := by
    rw [degreeSupport_iff inh] at mem ⊢
    exact ⟨mean ▸ mem.1,fun S ok c le => eq S ok ▸ mem.2 S ok c le⟩
  have least (q : V) (hq : q ∈ degreeSupport D g) : rankValue D g ≤ ‖q‖^2 := by
    rw [← rp.1]
    exact sharp _ ((rank_bound_of_member hq le_rfl).nested bot)
  obtain ⟨z,hz,_,best⟩ := support_minimum inh ⟨p,mem⟩
  have ez (x : V) (hx : x ∈ degreeSupport D g) (e : ‖x‖^2 = rankValue D g) : x = z :=
    (unique_minimum hz best x).mpr ⟨hx,fun q hq => e.le.trans (least q hq)⟩
  exact (ez y yp ry.1).trans (ez p mem rp.1).symm

end HeightGeometry
