import CapProximity

/-!
# An exact comparison of limit heights

Comparison on indicators suffices. Each finite grid gives
a sum of indicator costs. The closed height follows by
approximation. The scales may differ between the two models.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Multiplicity (represents_indicators)
open HeightGeometry.Rate
local notation "pt(" S ")" => (ofFamily U (fun k => RealFiltration.indicator (S k)))
local notation "mul₀(" j ")" => ((Nat.factorial j):ℝ)
local notation "fact" => (fun k : ℕ => (Nat.factorial k:ℝ≥0))
variable {q p : ℕ → ℝ≥0} {a : ℝ} {S : ℕ → A.M.Sub Unit}

theorem CapInclusion.transfer (h : CapInclusion A B f q p)
    (hq : ∀ k, 0 < q k) (lq : Tendsto q U atTop)
    (hp : ∀ k, 0 < p k) (lp : Tendsto p U atTop)
    (z : At (X := A) q ξ a) :
    At (X := B) p (f.subspaceHom.mapUltralimit ξ) a := by
  apply (grid_recovery hp lp).mpr
  intro ε he
  filter_upwards [fine_grids hq z he] with m hm
  obtain ⟨pos,N,v,x,rep,jumps,cap,near⟩ := hm
  obtain ⟨b,hb,le⟩ := (layer_height hq lq rep jumps).mp cap
  refine ⟨pos,N,_,_,f.subspaceHom.represents_mapUltralimit rep,
    fun k => (jumps k).map _,?_,b,fun i hi => ?_,le⟩
  · have u := f.subspaceHom.isNormPreservingContraction_mapUltralimit.dist_le
      ξ ((m:ℝ≥0)⁻¹ • x)
    rw [f.subspaceHom.isNormPreservingContraction_mapUltralimit.map_smul] at u
    exact u.trans_lt near
  exact (binary_degree hp lp _ _).mp (h.binary hq lq hp lp (hb i hi))

theorem cap_iff_at (hq : ∀ k, 0 < q k) (lq : Tendsto q U atTop)
    (hp : ∀ k, 0 < p k) (lp : Tendsto p U atTop) :
    CapInclusion A B f q p ↔
      ∀ (x : A) (b : ℝ), At (X := A) q x b → At (X := B) p (f.subspaceHom.mapUltralimit x) b := by
  refine ⟨fun h _ _ => h.transfer hq lq hp lp,fun g => cap_necessary hq lq hp lp ?_⟩
  intro X b t
  rw [← map_family f X]
  exact g _ b t

theorem cap_iff_height :
    CapInclusion A B f fact fact ↔
      ∀ (x : A) (b : ℝ), HeightLE (X := A) x b →
        HeightLE (X := B) (f.subspaceHom.mapUltralimit x) b := by
  have l : Tendsto fact U atTop :=
    NNReal.tendsto_coe_atTop.mp (by simpa only [NNReal.coe_natCast] using! tendsto_factorial_hyperfilter)
  rw [cap_iff_at NNReal.factorial_pos l NNReal.factorial_pos l]
  simp only [Rate.factorial]

theorem caps_iff_same_height {g : B.M.Hom A.M}
    (hf : PreservesMarks A.toAdelicModel B.toAdelicModel f)
    (hg : PreservesMarks B.toAdelicModel A.toAdelicModel g) :
    CapInclusion A B f fact fact ∧ CapInclusion B A g fact fact ↔
      ∀ (x : A) (b : ℝ), HeightLE (X := A) x b ↔
        HeightLE (X := B) (f.subspaceHom.mapUltralimit x) b := by
  rw [cap_iff_height,cap_iff_height]
  constructor
  · rintro ⟨h,k⟩ x b
    refine ⟨h x b,fun u => ?_⟩
    have r := k _ b u
    rwa [inverse_on_limit hf hg] at r
  intro h
  refine ⟨fun x b => (h x b).mp,fun y b u => ?_⟩
  rw [h,inverse_on_limit hg hf]
  exact u

end HeightGeometry.Tower
