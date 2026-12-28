import LayerExchange

/-!
# The subspace test for the full exchange inequality

The two output bounds can share their budget in a continuous
family parametrized by the closed unit interval. Compactness
allows passage from a common grid to the two limits.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset RealFiltration ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {q : ℕ → ℝ≥0} {x y : X} {a b : ℝ}
  {w : ℕ → X.M.Filtration} {R : ℕ}

open Multiplicity (represents_indicators)
local notation "U" => (hyperfilter ℕ)
local notation "C(" r ")" => (ofConst U (RealFiltration.const r) : X)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : X)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : X)

local notation "allX" => (ofConst U (indicator (⊤ : X.M.Sub Unit)) : X)
variable {T : X → ℝ}
  (cont : Continuous T)
  (hom : ∀ (s : ℝ≥0) (p : X), T (s • p) = s * T p)
  (layers : ∀ {N : ℕ} {v : ℕ → X.M.Filtration} {p : X}, Represents v p →
    (∀ k, (v k).HasIntegerJumps N) →
    T p + N * T (ofConst (hyperfilter ℕ) (indicator (⊤ : X.M.Sub Unit))) =
      ∑ i ∈ range (2*N), T (ofFamily (hyperfilter ℕ)
        (fun k => indicator ((v k).step ((i:ℝ)+1-N)))))
variable (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)

include cont hq large in
theorem closed_exchange : IsClosed {p : (X × ℝ) × (X × ℝ) |
    ∃ e f : ℝ, At q (p.1.1 ⊓ p.2.1) e ∧ At q (p.1.1 ⊔ p.2.1) f ∧
      e+f+submodularGap T p.1.1 p.2.1 ≤ p.1.2+p.2.2} := by
  let D (p : (X × ℝ) × (X × ℝ)) := p.1.2 + p.2.2 - submodularGap T p.1.1 p.2.1
  have cd : Continuous D := by unfold D submodularGap; fun_prop
  let A (s : ((X × ℝ) × (X × ℝ)) × Set.Icc (0:ℝ) 1) :=
    (s.1.1.1 ⊓ s.1.2.1,(s.2:ℝ)*D s.1)
  let B (s : ((X × ℝ) × (X × ℝ)) × Set.Icc (0:ℝ) 1) :=
    (s.1.1.1 ⊔ s.1.2.1,D s.1 - (s.2:ℝ)*D s.1)
  have cA := (closed q X).preimage (show Continuous A by unfold A; fun_prop)
  have cB := (closed q X).preimage (show Continuous B by unfold B; fun_prop)
  have c := isClosedMap_fst_of_compactSpace _ (cA.inter cB)
  refine Eq.mp (congrArg IsClosed ?_) c
  ext p
  constructor
  · rintro ⟨⟨u,r⟩,⟨l,h⟩,rfl⟩
    refine ⟨_,_,l,h,?_⟩
    dsimp only [A,B,D]
    linarith
  rintro ⟨e,f,l,h,le⟩
  have bound : e+f ≤ D p := le_sub_iff_add_le.mpr le
  have low := nonneg hq large l
  have high := nonneg hq large h
  obtain ⟨r,hr,eq⟩ : ∃ r ∈ Set.Icc (0:ℝ) 1, r*D p = e := by
    by_cases pos : 0 < D p
    · exact ⟨e/D p,⟨div_nonneg low pos.le,(div_le_one pos).mpr (by linarith)⟩,
        div_mul_cancel₀ _ pos.ne'⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [zero_mul]; linarith⟩
  refine ⟨(p,⟨r,hr⟩),⟨?_,?_⟩,rfl⟩
  · exact l.mono eq.ge
  exact h.mono (show f ≤ D p - r*D p by linarith)

include hom in
theorem scale_exchange (s : ℝ≥0) (e f : ℝ) (meet : At q (x ⊓ y) e)
    (join : At q (x ⊔ y) f) (le : e+f+submodularGap T x y ≤ a+b) :
    ∃ l h, At q (s • x ⊓ s • y) l ∧ At q (s • x ⊔ s • y) h ∧
        l+h+submodularGap T (s • x) (s • y) ≤ s*a+s*b := by
  have inf : s • x ⊓ s • y = s • (x ⊓ y) :=
    ((x.represents_out.smul s).inf (y.represents_out.smul s)).unique
      ((x.represents_out.inf y.represents_out).smul s) fun _ => (RealFiltration.smul_inf ..).symm
  have sup : s • x ⊔ s • y = s • (x ⊔ y) :=
    ((x.represents_out.smul s).sup (y.represents_out.smul s)).unique
      ((x.represents_out.sup y.represents_out).smul s) fun _ => (RealFiltration.smul_sup ..).symm
  simp only [submodularGap,inf,sup,hom]
  refine ⟨_,_,meet.smul s,join.smul s,?_⟩
  simpa only [submodularGap,mul_add,mul_sub] using mul_le_mul_of_nonneg_left le s.coe_nonneg

include layers cont hom hq large in
theorem exchange_from_subspaces (single : ∀ (S V : ℕ → X.M.Sub Unit) (c d : ℝ),
      At q pt(S) c → At q pt(V) d → ∃ e f : ℝ,
        At q (pt(S) ⊓ pt(V)) e ∧ At q (pt(S) ⊔ pt(V)) f ∧
        e + f + submodularGap T pt(S) pt(V) ≤ c + d) :
    ∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      ∃ e f : ℝ, At q (u ⊓ v) e ∧ At q (u ⊔ v) f ∧
        e + f + submodularGap T u v ≤ c + d := by
  intro u v c d l r
  refine (closed_exchange cont hq large).closure_subset (a := ((u,c),(v,d))) ?_
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  obtain ⟨m,⟨hm,N,_,w,rw,hg,hw,dw⟩,_,M,_,z,rz,hh,hz,dz⟩ :=
    ((fine_grids hq l (half_pos pos)).and (fine_grids hq r (half_pos pos))).exists
  obtain ⟨e,f,lo,hi,le⟩ := grid_exchange layers hq large single rw rz
    (fun k => (hg k).mono (le_max_left N M)) (fun k => (hh k).mono (le_max_right N M)) hw hz
  have scaled := scale_exchange hom (m:ℝ≥0)⁻¹ e f lo hi le
  refine ⟨(((m:ℝ≥0)⁻¹ • w,c+ε/2),((m:ℝ≥0)⁻¹ • z,d+ε/2)),?_,?_⟩
  · rw [NNReal.coe_inv,NNReal.coe_natCast,
      inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0),
      inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)] at scaled
    exact scaled
  simp only [Prod.dist_eq,max_lt_iff]
  have close (a : ℝ) : dist a (a+ε/2) < ε := by
    simpa [Real.dist_eq,abs_of_pos pos] using half_lt_self pos
  exact ⟨⟨dw.trans (half_lt_self pos),close c⟩,dz.trans (half_lt_self pos),close d⟩

end HeightGeometry.Rate
