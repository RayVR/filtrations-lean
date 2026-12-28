import LayerSupport

/-!
# Submodularity on a common grid

At each level the two output subspaces are the intersection
and the sum of the inputs. The local gap is a sum over the
same levels. This identity needs no sign hypothesis on the gaps.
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

variable {v : ℕ → X.M.Filtration}

theorem indicator_inf (S V : ℕ → X.M.Sub Unit) : pt(S) ⊓ pt(V) = pt(fun k => S k ⊓ V k) := by
  apply ((represents_indicators S).inf (represents_indicators V)).unique (represents_indicators _)
  intro k
  ext t
  simp only [step_inf,step_indicator]
  split_ifs <;> simp

theorem indicator_sup (S V : ℕ → X.M.Sub Unit) : pt(S) ⊔ pt(V) = pt(fun k => S k ⊔ V k) := by
  apply ((represents_indicators S).sup (represents_indicators V)).unique (represents_indicators _)
  intro k
  ext t
  simp only [step_sup,step_indicator]
  split_ifs <;> simp

theorem inf_level (w v : ℕ → X.M.Filtration) (R i : ℕ) :
    level((fun k => w k ⊓ v k),R,i) = level(w,R,i) ⊓ level(v,R,i) := by
  simpa only [step_inf] using (indicator_inf (X := X)
    (fun k => (w k).step ((i:ℝ)+1-R)) (fun k => (v k).step ((i:ℝ)+1-R))).symm

theorem sup_level (w v : ℕ → X.M.Filtration) (R i : ℕ) :
    level((fun k => w k ⊔ v k),R,i) = level(w,R,i) ⊔ level(v,R,i) := by
  simpa only [step_sup] using (indicator_sup (X := X)
    (fun k => (w k).step ((i:ℝ)+1-R)) (fun k => (v k).step ((i:ℝ)+1-R))).symm

include layers in
theorem gap_layers (rw : Represents w x) (rv : Represents v y)
    (hw : ∀ k, (w k).HasIntegerJumps R) (hv : ∀ k, (v k).HasIntegerJumps R) :
    submodularGap T x y =
      ∑ i ∈ range (2*R), submodularGap T level(w,R,i) level(v,R,i) := by
  have low := layers (rw.inf rv) fun k => (hw k).inf (hv k)
  have high := layers (rw.sup rv) fun k => (hw k).sup (hv k)
  simp_rw [inf_level w v] at low
  simp_rw [sup_level w v] at high
  simp only [submodularGap,sum_sub_distrib,sum_add_distrib]
  rw [← layers rw hw,← layers rv hv,← low,← high]
  ring

include layers hq large in
theorem grid_exchange (single : ∀ (S V : ℕ → X.M.Sub Unit) (c d : ℝ),
      At q pt(S) c → At q pt(V) d → ∃ e f : ℝ,
        At q (pt(S) ⊓ pt(V)) e ∧ At q (pt(S) ⊔ pt(V)) f ∧
        e + f + submodularGap T pt(S) pt(V) ≤ c + d)
    (rw : Represents w x) (rv : Represents v y)
    (hw : ∀ k, (w k).HasIntegerJumps R) (hv : ∀ k, (v k).HasIntegerJumps R)
    (hx : At q x a) (hy : At q y b) :
    ∃ e f : ℝ, At q (x ⊓ y) e ∧ At q (x ⊔ y) f ∧
      e + f + submodularGap T x y ≤ a + b := by
  obtain ⟨c,ca,lo⟩ := (layer_height hq large rw hw).mp hx
  obtain ⟨d,db,hi⟩ := (layer_height hq large rv hv).mp hy
  have one (i : ℕ) (mem : i ∈ range (2*R)) :
      ∃ e f : ℝ, At q (level(w,R,i) ⊓ level(v,R,i)) e ∧
        At q (level(w,R,i) ⊔ level(v,R,i)) f ∧
        e+f+submodularGap T level(w,R,i) level(v,R,i) ≤ c i+d i :=
    single _ _ _ _ (ca i mem) (db i mem)
  choose! e f he hf le using one
  refine ⟨∑ i ∈ range (2*R), e i,∑ i ∈ range (2*R), f i,?_,?_,?_⟩
  · refine (layer_height hq large (rw.inf rv) (fun k => (hw k).inf (hv k))).mpr ⟨e,?_,le_rfl⟩
    simpa only [inf_level w v] using he
  · refine (layer_height hq large (rw.sup rv) (fun k => (hw k).sup (hv k))).mpr ⟨f,?_,le_rfl⟩
    simpa only [sup_level w v] using hf
  rw [gap_layers layers rw rv hw hv,← sum_add_distrib,← sum_add_distrib]
  apply (sum_le_sum le).trans
  rw [sum_add_distrib]
  exact add_le_add lo hi

end HeightGeometry.Rate
