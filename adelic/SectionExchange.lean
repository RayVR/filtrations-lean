import DegreeBounds
import ParabolicStage

/-!
# Supermodularity from section counts

Riemann–Roch computes the degree of a subbundle from the
dimensions of its spaces of sections. These dimensions satisfy
the exchange inequality at every twist. Approximation of the
marks gives the uniform law for arbitrary limit weights.
-/

noncomputable section
open ParabolicBundle RankModule WeightCone BundleFiltration LimitBundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology Finset RealFiltration MetricLattice
  JetGeometry
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Layers

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

local notation "W" => Ultrapower M.Filtration
local notation "U" => (hyperfilter ℕ)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : LimitBundleFiltration W)
variable {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → Ultrapower M.Filtration)

local notation "gain(" p ")" => (∑ i, localParabolicDegree (ν i) (z i) (p))
local notation "markAt(" k ")" =>
  (fun i => scale (Ultrapower M.Filtration) k • Ultralimit.out (z i) k)
local notation "Γ" => (fun (k : ℕ) (A : Subbundle M) =>
  BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / (scale (Ultrapower M.Filtration) k : ℝ))
local notation "P" => degreeSupport (Subbundle.finiteDegree M) Γ

local notation "D₀" => (Subbundle.finiteDegree M : Set (Subbundle M))
local notation "E" => Degree.witnesses (Subbundle.finiteDegree M) Γ

open Subbundle

theorem integer_exchange {u : I → M.Filtration} {r : I → ℕ}
    (jumps : ∀ i, (u i).HasIntegerJumps (r i))
    {A B : Subbundle M} (ha : A ∈ finiteDegree M) (hb : B ∈ finiteDegree M) :
    BundleFiltration.parabolicDegree ν u (indicator A) +
      BundleFiltration.parabolicDegree ν u (indicator B) ≤
    BundleFiltration.parabolicDegree ν u (indicator (A ⊓ B)) +
      BundleFiltration.parabolicDegree ν u (indicator (A ⊔ B)) := by
  let G := parabolicSections ν u (fun i => (r i:ℝ))
  have count (e : ℕ) :
      dim (A.sections e ⊓ G e) + dim (B.sections e ⊓ G e) ≤
        dim ((A ⊓ B).sections e ⊓ G e) + dim ((A ⊔ B).sections e ⊓ G e) := by
    have j := (gc_span_sections e).monotone_u.le_map_sup A B
    have h := val_inf_supermodular (G e) (A.sections e) (B.sections e)
    have larger := val_mono (inf_le_inf_left (G e) j)
    rw [(gc_span_sections e).u_inf]
    simp only [inf_comm _ (G e)]
    exact h.trans (by rw [add_comm]; exact add_le_add_right larger _)
  have rr := fun {C : Subbundle M} (hc : C ∈ finiteDegree M) =>
    tendsto_sub_dim_inf_sections (ν := ν) jumps hc
  have value (a : ℝ) : a*val (A ⊓ B) + a*val (A ⊔ B) = a*val A + a*val B := by
    rw [← mul_add,add_comm (val (A ⊓ B)),val_sup_add_val_inf,mul_add]
  have lim := le_of_tendsto_of_tendsto'
    ((rr (Sublattice.inf_mem ha hb)).add (rr (Sublattice.sup_mem ha hb)))
    ((rr ha).add (rr hb)) fun e => by
      have dim := count e
      unfold G at dim
      linarith only [dim,value e]
  linarith only [lim,value (∑ i, r i : ℕ)]

private theorem weight_change (w : I → ℕ → M.Filtration)
    (rep : ∀ i, Represents (fun k => (scale W k)⁻¹ • w i k) (z i)) (S : ℕ → Subbundle M) :
    Tendsto (fun k => Γ k (S k) -
      BundleFiltration.parabolicDegree ν (fun i => w i k) (indicator (S k)) / scale W k)
      U (𝓝 0) := by
  have goal (i : I) :=
    tendsto_localDegree_div_scale (ν i) (z := z i) (rep i) (rep_indicator S)
  have stage (i : I) : Tendsto (fun k =>
      BundleFiltration.localDegree (ν i) (markAt(k) i) (indicator (S k)) / scale W k)
      U (𝓝 (localParabolicDegree (ν i) (z i) pt(S))) := by
    apply tendsto_localDegree_div_scale (ν i) _ (rep_indicator S)
    have nz (k : ℕ) := (scale_pos W k).ne'
    simpa only [inv_smul_smul₀ (nz _)] using! (z i).represents_out
  have lim := (tendsto_finsetSum Finset.univ (fun i _ => stage i)).sub
    (tendsto_finsetSum Finset.univ (fun i _ => goal i))
  simpa only [parabolicDegree_indicator,sub_div,sum_div,sub_sub_sub_cancel_right,
    sub_self] using! lim

theorem section_exchange : Degree.Exchange (Subbundle.finiteDegree M) Γ := by
  intro ε pos
  choose w r h using fun i => exists_isIntegralApproximation (z i)
  have jumps (k : ℕ) (i : I) := (h i).1 k
  have lim := weight_change ν z w (fun i => (h i).2)
  by_contra bad
  have pick (k : ℕ) : ∃ A ∈ finiteDegree M, ∃ C ∈ finiteDegree M,
      (¬ (∀ S ∈ finiteDegree M, ∀ T ∈ finiteDegree M,
        Γ k S + Γ k T ≤ Γ k (S ⊓ T) + Γ k (S ⊔ T) + ε) →
      Γ k (A ⊓ C) + Γ k (A ⊔ C) + ε < Γ k A + Γ k C) := by
    by_cases ok : ∀ S ∈ finiteDegree M, ∀ T ∈ finiteDegree M,
        Γ k S + Γ k T ≤ Γ k (S ⊓ T) + Γ k (S ⊔ T) + ε
    · exact ⟨⊥,bot_mem,⊥,bot_mem,fun h => (h ok).elim⟩
    push Not at ok
    obtain ⟨A,ha,C,hc,lt⟩ := ok
    exact ⟨A,ha,C,hc,fun _ => lt⟩
  choose A ha C hc fail using pick
  have t := ((lim A).add (lim C)).sub
    ((lim (fun k => A k ⊓ C k)).add (lim (fun k => A k ⊔ C k)))
  rw [zero_add,sub_self] at t
  have high : ε ≤ 0 := by
    apply ge_of_tendsto t
    filter_upwards [Ultrafilter.eventually_not.mpr bad] with k hk
    have raw := div_le_div_of_nonneg_right (integer_exchange ν (jumps k) (ha k) (hc k))
      (scale W k).coe_nonneg
    rw [add_div,add_div] at raw
    linarith only [raw,fail k hk]
  exact pos.not_ge high

end HeightGeometry.Layers
