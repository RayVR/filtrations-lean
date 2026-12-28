import StepDistance
import CongruentRows
import UnitLimit

/-!
# Every fixed depth sees the original regular weights

At each fixed depth the distance between the two
reductions is bounded by a constant divided by an
arbitrarily large integer. The bound holds uniformly
on steps, so it applies to all bounded flags.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule RealFiltration
  PlaceModule PlaceModule.IntegralStructure CatZeroCone CatZeroCone.Ultralimit
  FiltrationCone MetricLatticeHom Filter Topology Discrete Discrete.PartitionProfile
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A D : X.M.Sub Unit} (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+)
  {E : Type} [CommRing E] {σ : 𝓞 F →+* E}
  {ℓ : E →+* _ ⧸ ((X.lattices v).place.ballInterval n).annihilator}
  (above : ℓ.comp σ = algebraMap (𝓞 F) _)
local notation "L" => (X.lattices v)
local notation "r" => (IntegralStructure.reductionAlong (LocalLattices.toIntegralStructure L)
  (n : ℕ) above)
local notation "w" => (Reduction.subspaceHom (ι := Unit) r)
local notation "V" => (MetricLatticeHom.mapUltralimit w)


theorem change_scalars_distance (S T : X.M.Sub Unit) :
    dist ((r).app S) ((r).app T) = dist (((L).reduction n).app S) (((L).reduction n).app T) := by
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  exact (Subquotient.dist_coe ((r).app S) ((r).app T)).symm.trans
    (Subquotient.dist_coe (((L).reduction n).app S) (((L).reduction n).app T))

variable (t : ℕ → 𝓞 F) (pos : ∀ k, (t k : F) ≠ 0)
  (near : ∀ i : ℕ, ∀ᶠ k in hyperfilter ℕ, 1 - t k ∈ v.asIdeal ^ i)
local notation "e" => (splitEquiv h (fun k => (t k : F)) pos)
local notation "f" => (fun k => splitScale h (t k : F) (pos k))

include ha hd near in
theorem fixed_truncation (x : X) (B : ℝ≥0) : V (x.truncate B) = V (e (x.truncate B)) := by
  let K := (L).index (scaleRow (1 : 𝓞 F)) (A.directSum D)
  have rep := x.represents_out.truncate B
  have lim := ((w).represents_mapUltralimit rep).tendsto_dist
    ((w).represents_mapUltralimit (actions_represent f rep))
  have bound (d : ℕ+) :
      (d : ℝ) * (n : ℝ) * dist (V (x.truncate B)) (V (e (x.truncate B))) ^ 2 ≤
        8 * (B:ℝ)^2 * (2 * K) := by
    refine le_of_tendsto ((lim.pow 2).const_mul ((d : ℝ) * (n : ℝ))) ?_
    filter_upwards [near ((d : ℕ) * (n : ℕ))] with k hk
    let z := (x.out k).truncate B
    let a := (f k).subspaceHom (ι := Unit)
    have b := isBounded_truncate (x.out k) B
    have stage := bounded_step_distance B.2 (bound_image w b)
      (bound_image w (bound_image a b)) (K := 2 * K / ((d : ℝ) * (n : ℝ))) (fun c => by
        apply (le_div_iff₀' (by positivity)).mpr
        change (d : ℝ) * (n : ℝ) *
          dist ((r).app (z.step c)) ((r).app ((f k).app (z.step c))) ≤ _
        rw [change_scalars_distance]
        exact congruent_layers L h (split_index ha hd v) (pos k) n _ d hk)
    rw [← mul_div_assoc,le_div_iff₀' (by positivity)] at stage
    exact stage
  by_contra diff
  have p := dist_pos.mpr diff
  let D := dist (V (x.truncate B)) (V (e (x.truncate B)))
  have p' : 0 < (n : ℝ) * D ^ 2 := mul_pos (by positivity) (sq_pos_of_pos p)
  obtain ⟨m,hm⟩ := exists_nat_gt (8 * (B:ℝ)^2 * (2*K) / ((n : ℝ) * D^2))
  have violated := bound ⟨m+1,Nat.succ_pos _⟩
  rw [mul_assoc] at violated
  exact (not_lt.mpr violated) ((div_lt_iff₀ p').mp
    (hm.trans (by simp)))

include ha hd near in
theorem fixed_regular_depth (x : X) :
    V (e (boundedPart x)) = V (boundedPart x) := by
  have ce : Continuous e := (actions_embedding X f).isometry.continuous
  have cv : Continuous V :=
    (LipschitzWith.mk_one (w).isNormPreservingContraction_mapUltralimit.dist_le).continuous
  refine tendsto_nhds_unique_of_eventuallyEq
    ((cv.comp ce).continuousAt.tendsto.comp (tendsto_boundedPart x))
    (cv.continuousAt.tendsto.comp (tendsto_boundedPart x)) ?_
  exact .of_forall fun m => (fixed_truncation ha hd h v n above t pos near x m).symm

end JetGeometry
