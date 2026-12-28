import Height

/-!
# Local tests with a uniform residue

Choose a uniform variable modulo the square of a prime.
The two digit windows have the same local action as its
first residue up to the prescribed depth. Their sum is
fixed. At least one window loses half the inner product
with the residue. This gives a lower bound on contact.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

variable (X) in
theorem period_gap (v : V) :
    ∃ (E : SampleSpace → Unit → ZMod (v.p ^ 2)) (R : SampleSpace → Unit → ZMod (v.p ^ 1)),
      Uniform E ∧ Uniform R ∧ DependsOnVar (info X R) E ∧
      ∀ n : ℕ, ∃ y : X, IsCentered y ∧ DependsOnVar y E ∧
        ‖y‖ ^ 2 = Real.log v.p ∧ ⟪y,info X R⟫ ≤ Real.log v.p / 2 ∧
        v.pairing.SamePairing ((n:ℝ≥0) • y) ((n:ℝ≥0) • info X R) := by
  obtain ⟨E,R,x,W,hu,hr,eq,dep,_,_,norm,_,upper,many⟩ := centered_periods X v
  subst x
  refine ⟨E,R,hu,hr,dep,?_⟩
  intro n
  obtain ⟨y,z,cy,cz,dy,dz,split,ny,nz,py,pz⟩ := many n
  have bound := (inner_add_inner_le (info X R) y z).trans (split.symm ▸ upper :
    ⟪info X R,y ∔ z⟫ ≤ Real.log v.p)
  rw [CatZeroCone.inner_comm _ y,CatZeroCone.inner_comm _ z] at bound
  by_cases small : ⟪y,info X R⟫ ≤ Real.log v.p / 2
  · exact ⟨y,cy,dy,by rw [ny,norm],small,
      shallower (v := v) ny (s := n) (by simpa using py n le_rfl) le_rfl⟩
  exact ⟨z,cz,dz,by rw [nz,norm],by linarith only [small,bound],
    shallower (v := v) nz (s := n) (by simpa using pz n le_rfl) le_rfl⟩

theorem translated_contact (v : V) {x y z : X} {α : Type} {E : SampleSpace → α}
    (hx : DependsOnVar x E) (hy : DependsOnVar y E)
    (nor : ‖y‖ ^ 2 = Real.log v.p) (gap : ⟪y,x⟫ ≤ Real.log v.p / 2)
    (t : ℝ≥0) (same : v.pairing.SamePairing (t • y) (t • x)) (r : ℝ≥0)
    (drop : condProj E z = 0) (orth : ⟪z,y⟫ = 0) :
    v.normalizedLogNorm * ((t:ℝ) * ((r:ℝ) * (Real.log v.p / 2))) ≤
      contact v (z ∔ r • y) x t := by
  have proj : condProj E (z ∔ r • y) = r • y := by
    rw [(hy.nnreal_smul r).condProj_coneAdd (by
      rw [drop,CatZeroCone.inner_zero_right,CatZeroCone.inner_comm _ z,CatZeroCone.inner_smul_right,orth,mul_zero]),
      drop,zero_coneAdd]
  have hi := hx.inner_le_inner_condProj (z ∔ r • y)
  rw [proj,CatZeroCone.inner_smul_left] at hi
  have lo := inner_add_inner_le y z (r • y)
  rw [CatZeroCone.inner_comm y z,orth,CatZeroCone.inner_smul_right,
    CatZeroCone.inner_self,nor,zero_add,CatZeroCone.inner_comm y] at lo
  rw [contact,← same]
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  have low := v.pairing.inner_le_pairing (z ∔ r • y) (t • y)
  rw [CatZeroCone.inner_smul_right] at low ⊢
  refine le_trans ?_ (sub_le_sub low le_rfl)
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ t.coe_nonneg
  linarith only [lo,hi,mul_le_mul_of_nonneg_left gap r.coe_nonneg]

end JetGeometry
