import MovingTests
import LocalCriterion
import FibreDetermination

/-!
# Why fixed observations cannot certify finite degree

For each nonconstant member of the closed cone there is a
uniformly separated family indexed by all binary sequences.
Every member of that family agrees with the given one on all
fixed fibres and all local degrees. None has finite degree.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {S : Set (OnePoint F)} {D : ℝ}

private theorem separated_subfamily {X : Type*} [MetricSpace X] {Y : (ℕ → Bool) → X}
    {r : ℝ} (far : ∀ a b, a ≠ b → r ≤ dist (Y a) (Y b)) (x : X) :
    ∃ g : (ℕ → Bool) ↪ (ℕ → Bool), ∀ a, r/2 ≤ dist x (Y (g a)) := by
  by_cases near : ∃ a, dist x (Y a) < r/2
  · obtain ⟨a,close⟩ := near
    let f := fun (b : ℕ → Bool) (n : ℕ) => Nat.casesOn (motive := fun _ => Bool) n (!(a 0)) b
    have inj : Function.Injective f := fun _ _ eq => funext fun n => congrFun eq (n+1)
    refine ⟨⟨f,inj⟩,fun b => ?_⟩
    have ne : f b ≠ a := fun eq => (Bool.not_eq_self _).mp (congrFun eq 0)
    have tri := (far (f b) a ne).trans (dist_triangle _ x _)
    rw [dist_comm (Y (f b)) x] at tri
    change r/2 ≤ dist x (Y (f b))
    linarith only [tri,close]
  exact ⟨Function.Embedding.refl _,fun a => le_of_not_gt (fun h => near ⟨a,h⟩)⟩

/-- Two different fibres give an explicit lower bound on the
distances. The discrepancy from the original is at least half
the distance between the chosen fibres. -/
theorem degree_boundary (T : ℕ → Finset (OnePoint F)) (member : Ω ∈ hnClosure A)
    {p q : OnePoint F}
    (ne : Ω.fibre p ≠ Ω.fibre q) :
    let r := dist (Ω.fibre p) (Ω.fibre q)
    ∃ Y : (ℕ → Bool) → LimitBundleFiltration A,
      (∀ a, r/2 ≤ dist Ω (Y a) ∧ Y a ∉ hnClosure A ∧ ¬ (Y a).HasFiniteDegree ∧
        ‖Y a‖ = ‖Ω‖ ∧ ∀ s, (Y a).fibre s = Ω.fibre s ∧
          ∀ z : A, localParabolicDegree s z (Y a) = localParabolicDegree s z Ω) ∧
      (∀ a (s : ℕ → OnePoint F), (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) →
        movingFibre s (Y a) = movingFibre s Ω) ∧
      ∀ a b, a ≠ b → r ≤ dist (Y a) (Y b) := by
  intro r
  obtain ⟨Y,eq,keep,_,far⟩ := moving_tests (A := A) Ω.represents_out
    (show p ≠ q from fun e => ne (by rw [e])) T
  obtain ⟨g,away⟩ := separated_subfamily far Ω
  refine ⟨fun a => Y (g a),fun a => ?_,fun a => keep (g a),
    fun a b different => far _ _ (g.injective.ne different)⟩
  let Ψ := Y (g a)
  have outside : Ψ ∉ hnClosure A := by
    intro inside
    have same : Ω = Ψ := determined_by_fibres Set.infinite_univ member inside
      (fun s _ => (eq (g a) s).1.symm)
    have pos : 0 < r := dist_pos.mpr ne
    exact (dist_pos.mp ((half_pos pos).trans_le (away a))) same
  have norm : ‖Ψ‖ = ‖Ω‖ := by
    rw [← norm_fibre Ψ p,← norm_fibre Ω p]
    exact congrArg _ (eq (g a) p).1
  refine ⟨away a,outside,?_,norm,eq (g a)⟩
  intro finite
  apply outside
  apply (first_order_iff finite).mpr
  intro ε ep
  obtain ⟨δ,dp,good⟩ := first_order_contact member ep
  refine ⟨δ,dp,?_⟩
  filter_upwards [good] with s hs
  intro z le
  rw [(eq (g a) s).1,(eq (g a) s).2]
  exact hs z le

/-- Even a countable list of additional moving points cannot
certify finite degree for a nonconstant member. -/
theorem copies_without_degree (u : ℕ → ℕ → OnePoint F) (member : Ω ∈ hnClosure A)
    (nonconstant : ¬ ∃ z : A, Ω = const z) :
    ∃ (r : ℝ) (Y : (ℕ → Bool) → LimitBundleFiltration A), 0 < r ∧
      (∀ a, ¬ (Y a).HasFiniteDegree ∧ ∀ s, (Y a).fibre s = Ω.fibre s ∧
        ∀ z : A, localParabolicDegree s z (Y a) = localParabolicDegree s z Ω) ∧
      (∀ a i, movingFibre (u i) (Y a) = movingFibre (u i) Ω) ∧
      ∀ a b, a ≠ b → r ≤ dist (Y a) (Y b) := by
  have varies : ∃ p, Ω.fibre p ≠ Ω.fibre OnePoint.infty := by
    by_contra! constant
    exact nonconstant ⟨_,determined_by_fibres Set.infinite_univ member
      (constant_mem (Ω.fibre OnePoint.infty)) fun s _ => by rw [fibre_const,constant s]⟩
  obtain ⟨p,ne⟩ := varies
  classical
  let T := fun n => (Finset.range n).image (fun i => u i n)
  obtain ⟨Y,all,keep,far⟩ := degree_boundary T member ne
  refine ⟨_,Y,dist_pos.mpr ne,fun a => ⟨(all a).2.2.1,(all a).2.2.2.2⟩,fun a i => keep a _ ?_,far⟩
  filter_upwards [Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop
    (eventually_gt_atTop i)] with n hn
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hn,rfl⟩

end JetGeometry
