import AffineSections
import DiscCoordinates

/-!
# Section deficits of distinct discs

Two closed discs of the same radius are distinct precisely when
the distance of their centres exceeds their radius. No condition
on the centres is necessary for discs of different radii.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open RankModule ValuedModule MetricLattice RealFiltration Subbundle BundleFiltration
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {ι : Type} [Fintype ι] {M : RankModule F} {N : RankModule 𝔽̄_[𝔭.p]}
  (r : M.Reduction 𝔭.toResidue N) (a b : ι → F) (nz : ∀ i, b i ≠ 0)
  (diff : ∀ i j : ι, j ≠ i → 𝔭.valuation F (b i) = 𝔭.valuation F (b j) →
    𝔭.valuation F (b j) < 𝔭.valuation F (a i - a j))

local notation "φ" i:max => affineLine (a i) (b i) (nz i)

include diff

/-- For n distinct discs, the deficit at length ne bounds the sum of the n
reduced deficits at length e. -/
theorem disc_deficits (x : Subbundle M) {e : ℕ} (he : 1 < e)
    (fixed : ∀ t : 𝓞 F, (σ₀ t)^e = σ₀ t) :
    ∑ i, (r.subbundleHom (Subbundle.pullback (φ i) x)).sectionDeficit e ≤
      x.sectionDeficit (Fintype.card ι * e) := by
  classical
  have relative (i j : ι) :
      ∃ u v w : 𝓞 F, incl w ≠ 0 ∧ incl u = incl w * (b i / b j) ∧
        incl v = incl w * ((a i - a j) / b j) ∧
        (j = i → σ₀ u = 1 ∧ σ₀ v = 0 ∧ σ₀ w = 1) ∧
        (σ₀ w = 0 → σ₀ u ≠ 0 ∨ σ₀ v ≠ 0) ∧
        (j ≠ i → σ₀ w ≠ 0 → ν (b i) < ν (b j) ∧ σ₀ u = 0) := by
    by_cases h : j = i
    · subst j
      exact ⟨1,0,1,by simp [nz]⟩
    obtain ⟨u,v,w,hw,hu,hv,outside,inside⟩ :=
      disc_coordinates 𝔭 (b i) (a i-a j) (b j) (nz j) (diff i j h)
    exact ⟨u,v,w,hw,hu,hv,fun eq => (h eq).elim,outside,fun _ => inside⟩
  choose u v w hw hu hv self outside inside using relative
  let E := inverseColumns e a b
  let L := x.sections (Fintype.card ι * e)
  let y (i) := r.subbundleHom (Subbundle.pullback (φ i) x)
  have sections (i) := reduced_sections r a b nz i (Nat.zero_lt_of_lt he)
    (u i) (v i) (w i) (hw i) (hu i) (hv i) x
  have rank := block_dimensions (g := fun i => OrderDual.toDual (ν (b i))) he
    (fun i => σ₀ ∘ u i) (fun i => σ₀ ∘ v i) (fun i => σ₀ ∘ w i)
    (fun i => self i i rfl) (fun i j _ => outside i j)
    (fun i j ne unit => ⟨(inside i j ne unit).1,(inside i j ne unit).2,fixed _,fixed _⟩)
    (r.app (L.comap E)) y sections
  rw [r.dim_app] at rank
  have dims := (column_comap E L (by simp)).trans rank
  simp only [sectionDeficit,MetricLatticeHom.val_map,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  exact sub_le_sub_left dims _

/-- The reduced degrees of a subbundle at distinct discs share one bound. -/
theorem disc_degrees {x : Subbundle M} (hx : x ∈ Subbundle.finiteDegree M) :
    ∑ i, (r.subbundleHom (Subbundle.pullback (φ i) x)).quotientDegree ≤ x.quotientDegree := by
  obtain ⟨q,hq,fixed⟩ := residue_exponents 𝔭
  have big := tendsto_pow_atTop_atTop_of_one_lt hq
  let y (i) := r.subbundleHom (Subbundle.pullback (φ i) x)
  have lim (i) : Tendsto (fun n : ℕ => (y i).sectionDeficit (q^n)) atTop (𝓝 (y i).quotientDegree) :=
    (tendsto_sectionDeficit (r.subbundleHom_mem (Subbundle.pullback_mem_finiteDegree (φ i) hx))).comp big
  refine le_of_tendsto (tendsto_finsetSum _ (fun i _ => lim i)) ?_
  filter_upwards [big.eventually (eventually_gt_atTop 1)] with n he
  exact (disc_deficits 𝔭 r a b nz diff x he (fixed n)).trans (le_ciSup hx _)

/-- Integration gives the degree inequality for a filtration with finite degree steps. -/
theorem filtered_discs {ξ : BundleFiltration M} (h : ξ.HasFiniteDegreeSteps) :
    ∑ i, BundleFiltration.quotientDegree ((ξ.map (Subbundle.pullback (φ i))).map r.subbundleHom) ≤
      ξ.quotientDegree := by
  simp only [BundleFiltration.quotientDegree,lovasz_map]
  rw [← h.isFinite.lovasz_sum]
  apply h.isFinite.lovasz_mono
  · rw [Finset.sum_eq_zero]
    · simp
    intro i _
    rw [(Subbundle.pullback (φ i)).map_bot',r.subbundleHom.map_bot']
    simp
  · rw [Finset.sum_eq_zero]
    · simp
    intro i _
    rw [(Subbundle.pullback (φ i)).map_top',r.subbundleHom.map_top']
    simp
  exact fun t => disc_degrees 𝔭 r a b nz diff (h.stepsIn t)

end JetGeometry
