import RamificationSteps

/-!
# The cost of the pulled parabolic condition

The m blocks of sections impose at least m times the original
codimension on the pullback. The limit formula for the section
deficit then gives the reverse inequality for the local degree.
-/

noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration
open MvPolynomial (bind₁)
open scoped OnePoint NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K} {e m : ℕ}
  {φ : RationalMap K} {s : OnePoint K}

open Filter Topology Subbundle BundleFiltration CatZeroCone

private theorem codimension {ι κ : Type} [Fintype ι] [Fintype κ]
    (T : Matrix κ ι K) {U A : M.Sub ι} {V B : M.Sub κ}
    (image : U.map T ≤ V) (reflects : B.comap T ≤ A) :
    dim U - dim (U ⊓ A) ≤ dim V - dim (V ⊓ B) := by
  have small : U.infComap T (V ⊓ B) ≤ U ⊓ A := by
    intro v hv
    obtain ⟨h,h'⟩ := Sub.mem_infComap.mp hv
    exact Sub.mem_inf.mpr ⟨h,reflects (Sub.mem_comap.mpr (Sub.mem_inf.mp h').2)⟩
  have large : U.mapSup T (V ⊓ B) ≤ V := by
    rw [Sub.mapSup_eq]
    exact sup_le image inf_le_left
  unfold dim
  linarith only [val_mapSup_add_val_infComap U T (V ⊓ B),val_mono small,val_mono large]

variable [Infinite K] {z : M.Filtration} {R : ℕ} {x : Subbundle M}

/-- At each finite stage the required codimension grows by at
least the multiplicity. No limit or density is needed here. -/
theorem ramified_codimension (hz : z.HasIntegerJumps R)
    (exactOrder : φ.multiplicity s (φ s) = m) (x : Subbundle M) (e : ℕ) :
    let l := φ.degree * (e-1) + 1 + (m-1)
    let y := pullback φ x
    m * (dim (x.sections e) - dim (x.sections e ⊓ (jetFiltration (φ s) e z).step R)) ≤
      dim (y.sections l) - dim (y.sections l ⊓
        (jetFiltration s l ((m : ℝ≥0) • z)).step ((m*R : ℕ) : ℝ)) := by
  intro l y
  have h := codimension (ramifiedMatrix φ s m e) (ramified_sections φ s x m e)
    (ramified_step hz exactOrder)
  simpa only [Sub.pi_inf_pi,dim_pi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sub,Nat.cast_mul] using h

/-- The limit of the codimension is the maximal possible
weight on the fibre minus its local degree. -/
theorem local_cost (hz : z.HasIntegerJumps R) (s : OnePoint K) (hx : x ∈ finiteDegree M) :
    Tendsto (fun e => dim (x.sections e) - dim (x.sections e ⊓
      (jetFiltration s e z).step R)) atTop (𝓝 (R * val x - localDegree s z (indicator x))) := by
  have loss := tendsto_sub_dim_inf_step_jetFiltration hz le_rfl (tendsto_sectionDeficit hx)
    (x.isSaturatedAt_sections s) (Eventually.of_forall x.isSaturatedAt_sections)
  simpa only [sectionDeficit,sub_sub_sub_cancel_left,add_sub_cancel_left] using
    loss.sub (tendsto_sectionDeficit hx)

/-- Pullback multiplies the local degree of an indicator by
the exact order at the point. -/
theorem ramified_indicator (hz : z.HasIntegerJumps R)
    (exactOrder : φ.multiplicity s (φ s) = m) (hx : x ∈ finiteDegree M) :
    localDegree s ((m : ℝ≥0) • z) (indicator (pullback φ x)) =
      m * localDegree (φ s) z (indicator x) := by
  have large : Tendsto (fun e : ℕ => φ.degree * (e-1) + 1 + (m-1)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    have le := Nat.mul_le_mul_right (n-1) (show 1 ≤ φ.degree from φ.degree_pos)
    simp only [one_mul] at le
    change n ≤ _
    omega
  have comp := le_of_tendsto_of_tendsto'
    ((local_cost hz (φ s) hx).const_mul (m : ℝ))
    ((local_cost (hz.natCast_smul m) s (pullback_mem_finiteDegree φ hx)).comp large)
    (fun e => ramified_codimension hz exactOrder x e)
  rw [MetricLatticeHom.val_map,Nat.cast_mul] at comp
  refine le_antisymm (by linarith only [comp]) ?_
  simpa only [RealFiltration.map_indicator] using mul_localDegree_le s (indicator x) hz exactOrder.ge

/-- Extension from finite subbundles to all bundle filtrations
uses continuity and integration over the steps. -/
theorem ramified_local_degree (hz : z.HasIntegerJumps R)
    (exactOrder : φ.multiplicity s (φ s) = m) (ξ : BundleFiltration M) :
    localDegree s ((m : ℝ≥0) • z) (ξ.map (pullback φ)) =
      m * localDegree (φ s) z ξ := by
  have step (U : Subbundle M) : localDegree s ((m : ℝ≥0) • z) (indicator (pullback φ U)) =
      m * localDegree (φ s) z (indicator U) :=
    dense_finiteDegree.induction (fun _ => ramified_indicator hz exactOrder)
      (isClosed_eq (by fun_prop) (by fun_prop)) U
  refine dense_isFinite.induction (fun η finite => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  rw [localDegree,FiltrationPairing.eq_lovasz _ (finite.map _),lovasz_map,localDegree,
    FiltrationPairing.eq_lovasz _ finite,← lovasz_const_mul]
  exact congrArg (fun f => lovasz f η) (funext step)

end JetGeometry
