import EntropyGraphs
import AtScale

/-!
# A family on the centered unit sphere of height zero

Every member is opposite to the same point. Both the point
and the family have height zero in every filtration cone.
The squared chord length is twice the normalized rank.
-/

noncomputable section
open CatZeroCone ModP ModP.EntropyCone Discrete Discrete.PartitionProfile NumberField FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Entropy
variable {F : Type} [Field F] [NumberField F] (A : FiltrationCone F)
local notation "at₀(" x ")" => (point A x)

theorem scaled_point (c : ℝ≥0) (x : PartitionProfile) :
    IsCentered (c • at₀(x)) ∧ HeightLE (X := A) (c • at₀(x)) 0 := by
  refine ⟨⟨isSubcone_centered.smul_mem c _ (point_mem_centered x)⟩,fun Λ => ?_⟩
  rw [lipschitzHeight_smul,lipschitzHeight_point]
  simp

theorem unit_graphs (k I : Type) [Field k] [Fintype k] [Fintype I] [Nonempty I] :
    ∃ (r : A) (p : Matrix I I k → A), IsCentered r ∧ HeightLE (X := A) r 0 ∧ ‖r‖ = 1 ∧
      ∀ P, IsCentered (p P) ∧ HeightLE (X := A) (p P) 0 ∧ ‖p P‖ = 1 ∧
        IsOpposite (p P) r ∧ ∀ Q,
          dist (p P) (p Q) ^ 2 = 2 * ((P-Q).rank : ℝ) / Fintype.card I := by
  obtain ⟨r,p,e⟩ := graph_points A k I
  let m := (Fintype.card I:ℝ) * Real.log (Fintype.card k)
  have l : 0 < Real.log (Fintype.card k) := Real.log_pos
    (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have pos : 0 < m := mul_pos (by positivity) l
  let c : ℝ≥0 := ⟨(Real.sqrt m)⁻¹,by positivity⟩
  have sc : (c:ℝ)^2 = m⁻¹ := by
    change (Real.sqrt m)⁻¹ ^ 2 = _
    rw [inv_pow,Real.sq_sqrt pos.le]
  have unit (P) : ‖c • at₀(p P)‖ = 1 := by
    rw [CatZeroCone.norm_smul]
    have u : ‖at₀(p P)‖ = Real.sqrt m := by
      rw [← show ‖at₀(p P)‖^2 = m from (e P).2.1,Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
    rw [u]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr pos).ne'
  refine ⟨c • at₀(r),fun P => c • at₀(p P),(scaled_point A c r).1,
    (scaled_point A c r).2,((e 0).1.smul c).norm_eq.trans (unit 0),fun P =>
    ⟨(scaled_point A c _).1,(scaled_point A c _).2,unit P,(e P).1.smul c,fun Q => ?_⟩⟩
  rw [CatZeroCone.dist_smul_smul,mul_pow,sc,(e P).2.2 Q]
  unfold m
  field_simp

end HeightGeometry.Entropy
