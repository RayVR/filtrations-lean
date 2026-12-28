import UniformProfile

/-!
# Three independent observations in one frame

For a joint uniform triple choose disjoint sets of sites.
One permutation transports the three partitions at once.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {A B C : Type} {X : SampleSpace → A} {Y : SampleSpace → B}
  {Z : SampleSpace → C} {I J : Finset Site} {g : LocalPerm}

theorem move_kernel {X' : SampleSpace → A}
    (eq : Setoid.ker X = Setoid.ker (pattern I)) (move : g • X = X') :
    Setoid.ker X' = Setoid.ker (g • pattern I) := by
  subst X'
  apply Setoid.ext
  intro ω ζ
  change Setoid.ker X ((g⁻¹).val ω) ((g⁻¹).val ζ) ↔
    Setoid.ker (pattern I) ((g⁻¹).val ω) ((g⁻¹).val ζ)
  rw [eq]

theorem independent_pair (hx : Setoid.ker X = Setoid.ker (pattern I))
    (hy : Setoid.ker Y = Setoid.ker (pattern J)) (d : Disjoint I J) : Independent X Y :=
  (independent_pattern d).mono (fun _ _ h => hx.ge h) (fun _ _ h => hy.ge h)

theorem triple (h : Uniform (pair X (pair Y Z))) :
    ∃ (g : LocalPerm) (I J T : Finset Site),
      Disjoint I (J ∪ T) ∧ Disjoint J T ∧
      Setoid.ker X = Setoid.ker (g • pattern I) ∧
      Setoid.ker Y = Setoid.ker (g • pattern J) ∧
      Setoid.ker Z = Setoid.ker (g • pattern T) := by
  have _ := h.fst.nonempty
  have _ := h.fst.finite
  have _ := h.snd.fst.nonempty
  have _ := h.snd.fst.finite
  have _ := h.snd.snd.nonempty
  have _ := h.snd.snd.finite
  obtain ⟨T,_,z,uz,hz⟩ := exists_uniform_ker_eq_ker_pattern C ∅
  obtain ⟨J,dj,y,uy,hy⟩ := exists_uniform_ker_eq_ker_pattern B T
  obtain ⟨I,di,x,ux,hx⟩ := exists_uniform_ker_eq_ker_pattern A (J ∪ T)
  have yz : Uniform (pair y z) := (independent_pair hy hz dj).uniform_pair uy uz
  have yz' : Setoid.ker (pair y z) = Setoid.ker (pattern (J ∪ T)) := by
    have e : ∀ U, (1 : LocalPerm) • pattern U = pattern U := fun _ => one_smul ..
    simpa only [e] using pair_kernel (g := 1) (I := J) (J := T)
      (by rw [e]; exact hy : Setoid.ker y = _) (by rw [e]; exact hz : Setoid.ker z = _)
  obtain ⟨g,ex,eyz⟩ := ((independent_pair hx yz' di).uniform_pair ux yz).exists_smul_eq_and h
  have ey : g • y = Y := funext fun ω => congrArg Prod.fst (congrFun eyz ω)
  have ez : g • z = Z := funext fun ω => congrArg Prod.snd (congrFun eyz ω)
  exact ⟨g,I,J,T,di,dj,move_kernel hx ex,move_kernel hy ey,move_kernel hz ez⟩

end HeightGeometry.Observations
