import LimitTransport
import ScaledSections

/-!
# Coordinate changes that vary with the representative index

A different automorphism at every index still defines a map
on the limit cone. The common Lipschitz bound makes the map
independent of representatives. Pulling back an optimal
representative in each direction proves equality of degrees.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped MatrixGroups NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K}
open MetricLatticeHom LimitBundleFiltration CatZeroCone.Ultralimit
variable [Infinite K] {X : Type*} [CatZeroCone X] [WeightCone K M X]
  {Ω : LimitBundleFiltration X} (f : ℕ → RationalMap K)

/-- Change the variable separately at each index. -/
def varying (Ω : LimitBundleFiltration X) : LimitBundleFiltration X :=
  Ultralimit.map (fun n => RealFiltration.map (Subbundle.pullback (f n))) Ω

theorem represents_varying {ξ : ℕ → BundleFiltration M} (h : Represents ξ Ω) :
    Represents (fun n => (ξ n).map (Subbundle.pullback (f n))) (varying f Ω) :=
  h.map (fun n => RealFiltration.lipschitzWith_map (Subbundle.pullback (f n)))
    fun n => RealFiltration.map_zero (Subbundle.pullback (f n))

theorem norm_varying : ‖varying f Ω‖ = ‖Ω‖ := by
  have h := Ω.represents_out
  exact tendsto_nhds_unique (represents_varying f h).tendsto_norm
    (by simpa only [RealFiltration.norm_map] using h.tendsto_norm)

/-- A point fixed at every index keeps its entire limit fibre. -/
theorem varying_fixed (s : OnePoint K) (fix : ∀ n, f n s = s) :
    (varying f Ω).limitFibre s = Ω.limitFibre s := by
  have lhs := represents_mapUltralimit (Subbundle.fibre s) (represents_varying f Ω.represents_out)
  have rhs := represents_mapUltralimit (Subbundle.fibre s) Ω.represents_out
  exact lhs.unique rhs fun n => RealFiltration.ext fun t => by
    change Subbundle.fibre s (Subbundle.pullback (f n) ((Ω.out n).step t)) =
      Subbundle.fibre s ((Ω.out n).step t)
    rw [Subbundle.fibre_pullback,fix]

theorem varying_degree_le (one : ∀ n, (f n).degree = 1) (finite : Ω.HasFiniteDegree) :
    (varying f Ω).DegreeLE Ω.degree := by
  obtain ⟨ξ,D,rep,lim,bound⟩ := finite.degreeLE
  refine ⟨_,D,represents_varying f rep,lim,fun n =>
    ⟨(bound n).1.pullback (f n),le_trans ?_ (bound n).2⟩⟩
  exact div_le_div_of_nonneg_right
    (by simpa only [one,Nat.cast_one,one_mul] using (bound n).1.quotientDegree_pullback_le (f n))
    (by positivity)

/-- Even when the parameters change with the index, the inverse charts recover
the original limit filtration. -/
theorem varying_inverse (g : ℕ → RationalMap K)
    (comp : ∀ n, ∀ᶠ s in cofinite, f n (g n s) = s) (finite : Ω.HasFiniteDegree) :
    varying g (varying f Ω) = Ω := by
  obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
  exact (rep.unique (represents_varying g (represents_varying f rep)) fun n =>
    RealFiltration.ext fun t => inverse_subbundle _ _ (comp n) ((bound n).1.stepsIn t)).symm

/-- Varying coordinate changes of degree one preserve the degree of the limit,
even if the parameters have no limit in the ground field. -/
theorem varying_degree (g : ℕ → RationalMap K) (one : ∀ n, (f n).degree = 1)
    (one' : ∀ n, (g n).degree = 1)
    (comp : ∀ n, ∀ᶠ s in cofinite, f n (g n s) = s) (finite : Ω.HasFiniteDegree) :
    (varying f Ω).HasFiniteDegree ∧ (varying f Ω).degree = Ω.degree := by
  have h := degreeLE_iff.mp (varying_degree_le f one finite)
  have back := (varying_degree_le g one' h.1).degree_le
  rw [varying_inverse _ _ comp finite] at back
  exact ⟨h.1,h.2.antisymm back⟩

/-- A dilation preserves the degree and both marked fibres, even if its scale varies. -/
theorem varying_dilation (c : ℕ → K) (nz : ∀ n, c n ≠ 0) (finite : Ω.HasFiniteDegree) :
    let Ψ := varying (fun n => scaleLine _ (nz n)) Ω
    Ψ.HasFiniteDegree ∧ Ψ.degree = Ω.degree ∧ ‖Ψ‖ = ‖Ω‖ ∧
    Ψ.limitFibre (.some 0) = Ω.limitFibre (.some 0) ∧
    Ψ.limitFibre .infty = Ω.limitFibre .infty := by
  have h := varying_degree (fun n => scaleLine _ (nz n))
    (fun n => scaleLine _ (inv_ne_zero (nz n))) (fun _ => rfl) (fun _ => rfl)
    (fun n => Eventually.of_forall fun s => by cases s <;> simp [nz]) finite
  exact ⟨h.1,h.2,norm_varying _,varying_fixed _ _ (by simp),varying_fixed _ _ (by simp)⟩

end JetGeometry
