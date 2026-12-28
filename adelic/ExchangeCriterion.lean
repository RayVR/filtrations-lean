import IndicatorSum

/-!
# Three equivalent inequalities

The two product estimates have a common test before any
Lipschitz regularization. A perturbation can be arbitrary if
it is continuous, homogeneous, linear on layers and respects
opposite translations. There is no assumption of convexity.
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

variable (move : ∀ (u v : X) (r : ℝ), T (u.shift r) + T (v.shift (-r)) = T u + T v)
  (sort : ∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      ∃ e f : ℝ, At q (u ⊓ v) e ∧ At q (u ⊔ v) f ∧
        e + f + submodularGap T u v ≤ c + d)

include hq large move sort in
private theorem budget_path (hx : At q x a) (hy : At q y b) (r : ℝ) (n : ℕ) :
    let p := balance x y r n
    ∃ c d, At q p.1 c ∧ At q p.2 d ∧ c+d-T p.1-T p.2 ≤ a+b-T x-T y := by
  induction n with
  | zero => exact ⟨a,b,hx,hy,le_rfl⟩
  | succ n ih =>
    obtain ⟨c,d,l,h,old⟩ := ih
    obtain ⟨e,f,left,right,next⟩ := sort _ _ _ _ l h
    rw [balance]
    refine ⟨e,f,left.shift hq large _,right.shift hq large _,?_⟩
    rw [sub_sub,move]
    unfold submodularGap at next
    linarith only [next,old]

include hq large cont hom move sort in
private theorem add_pair (hx : At q x a) (hy : At q y b) {r : ℝ}
    (hr : 0 ≤ r) (h : x ≤ y.shift r) (h' : y ≤ x.shift r) :
    At q (x ∔ y) (a+b-T x-T y+T (x ∔ y)) := by
  let C := a+b-T x-T y
  let K := {z : X | At q z (C+T z)}
  have cl : IsClosed K := (closed q X).preimage
    (continuous_id.prodMk (continuous_const.add cont))
  have twice (p : X) (c : ℝ) (hp : At q p c) (le : 2*(c-T p) ≤ C) : p ∔ p ∈ K := by
    have eq : p ∔ p = (2:ℝ≥0) • p := by
      simpa only [one_smul,one_add_one_eq_two] using smul_coneAdd_smul 1 1 p
    change At q _ _
    rw [eq,hom]
    apply (hp.smul 2).mono
    rw [NNReal.coe_two]
    linarith
  refine cl.closure_subset (Metric.mem_closure_iff.mpr fun ε pos => ?_)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2*r)
  rw [mul_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const pos).exists
  let p := balance x y r n
  obtain ⟨sm,lo,hi⟩ := balance_estimate hr h h' n
  have near : dist p.1 p.2 < ε :=
    (dist_bound (by positivity) lo hi).trans_lt (by rwa [← mul_assoc])
  obtain ⟨c,d,l,u,le⟩ := budget_path hq large move sort hx hy r n
  change c+d-T p.1-T p.2 ≤ C at le
  by_cases cheap : 2*(c-T p.1) ≤ C
  · refine ⟨_,twice p.1 c l cheap,?_⟩
    rw [← sm]
    exact (dist_coneAdd_coneAdd_le p.1 p.2 p.1 p.1).trans_lt
      (by simpa only [dist_self,zero_add,dist_comm p.2 p.1] using near)
  refine ⟨_,twice p.2 d u (by linarith),?_⟩
  rw [← sm]
  exact (dist_coneAdd_coneAdd_le p.1 p.2 p.2 p.2).trans_lt (by simpa using near)

include hq large cont hom move sort in
theorem sum_from_sort : ∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      At q (u ∔ v) (c + d - T u - T v + T (u ∔ v)) := by
  intro x y a b l h
  let f (z : (X × ℝ) × (X × ℝ)) :=
    (z.1.1 ∔ z.2.1,z.1.2 + z.2.2 - T z.1.1 - T z.2.1 + T (z.1.1 ∔ z.2.1))
  have hf : Continuous f := by unfold f; fun_prop
  refine extend_two (P := fun z => At q (f z).1 (f z).2) l h ((closed q X).preimage hf) ?_
  intro u v c d hu hv
  obtain ⟨_,_,left,_⟩ := id hu
  obtain ⟨_,_,right,_⟩ := id hv
  obtain ⟨r,pos,lo,hi⟩ := approximation_width left right
  exact add_pair cont hom hq large move sort (of_mem hu) (of_mem hv) pos lo hi

include hq large cont hom move layers in
theorem sum_iff_subspaces :
    (∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      At q (u ∔ v) (c + d - T u - T v + T (u ∔ v))) ↔
    (∀ (S V : ℕ → X.M.Sub Unit) (c d : ℝ),
      At q pt(S) c → At q pt(V) d → ∃ e f : ℝ,
        At q (pt(S) ⊓ pt(V)) e ∧ At q (pt(S) ⊔ pt(V)) f ∧
        e + f + submodularGap T pt(S) pt(V) ≤ c + d) :=
  ⟨subspaces_from_sum layers hq large,fun h =>
    sum_from_sort cont hom hq large move (exchange_from_subspaces cont hom layers hq large h)⟩

include hq large cont hom move layers in
theorem sum_iff_exchange :
    (∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      At q (u ∔ v) (c + d - T u - T v + T (u ∔ v))) ↔
    (∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      ∃ e f : ℝ, At q (u ⊓ v) e ∧ At q (u ⊔ v) f ∧
        e + f + submodularGap T u v ≤ c + d) :=
  ⟨fun h => exchange_from_subspaces cont hom layers hq large
    (subspaces_from_sum layers hq large h),sum_from_sort cont hom hq large move⟩

end HeightGeometry.Rate
