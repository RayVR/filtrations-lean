import SymbolRank

/-!
# The logarithm of the number of states is a symmetric submodular cut

This calculation allows any integral matrix. The output group
can be smaller than the full space of possible right hand sides.
-/

noncomputable section
open NumberField Matrix MeasureTheory Finset Discrete Gaussian
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
variable {F : Type} [Field F] [NumberField F] {I J : Type} [Fintype I] [Fintype J]
  (p : Matrix I J (𝓞 F)) (d : ℕ+)
local notation "R" => (𝓞 F ⧸ Ideal.span ({(d:𝓞 F)} : Set (𝓞 F)))
local notation "hom₀" => (Ideal.Quotient.mk (Ideal.span ({(d:𝓞 F)} : Set (𝓞 F))))
local notation "bill₀(" S ")" => (stateLog p d (S : Set J) (S : Set J)ᶜ)
local notation "cost₀" => (fun a : Finset J => bill₀(a))

variable [DecidableEq J]
local notation "U(" S ")" =>
  (AddMonoidHom.range (LinearMap.toAddMonoidHom
    (Matrix.toLin' (restrictColumns (p.map hom₀) S))))
local notation "r(" S ")" => (Real.log (Nat.card ↥U(S)))

theorem log_cut (S : Set J) : bill₀(S) = r(S) + r((Sᶜ)) - r((Set.univ : Set J)) := by
  have : Finite R := finite_alphabet d
  have m (S : Set J) : matrixOver p d S = restrictColumns (p.map hom₀) S := by
    ext i j
    by_cases a : j ∈ S <;> simp [matrixOver,restrictColumns,a]
  have k := log_subgroup U(S) U((Sᶜ))
  rw [← range_union,Set.union_compl_self] at k
  rw [stateLog,commonOutputs,m,m,eq_sub_iff_add_eq,add_comm]
  exact k

theorem log_cut_sub (S T : Set J) :
    bill₀((S ∪ T)) + bill₀((S ∩ T)) ≤ bill₀(S) + bill₀(T) := by
  have : Finite R := finite_alphabet d
  rw [log_cut,log_cut,log_cut,log_cut,Set.compl_union,Set.compl_inter]
  linarith only [rank_submodular (p.map hom₀) S T,rank_submodular (p.map hom₀) Sᶜ Tᶜ]

omit [NumberField F] [DecidableEq J] [Fintype I] in
theorem log_cut_zero : cost₀ ∅ = 0 := by
  have e : Set.range (matrixOver p d ∅).mulVec = {0} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      apply Set.mem_singleton_iff.mpr
      ext i
      simp [matrixOver,restrictColumns,mulVec,dotProduct]
    rintro rfl
    exact ⟨0,mulVec_zero _⟩
  have z : (0 : I → R) ∈ Set.range (matrixOver p d (∅ : Set J)ᶜ).mulVec := ⟨0,mulVec_zero _⟩
  simp only [Finset.coe_empty,stateLog,commonOutputs,e,
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr z),Nat.card_unique,Nat.cast_one,Real.log_one]

omit [NumberField F] [Fintype I] in
theorem log_cut_sym (s : Finset J) : cost₀ sᶜ = cost₀ s := by
  simp only [Finset.coe_compl,compl_compl,stateLog,commonOutputs,Set.inter_comm]

theorem log_cut_submodular (s t : Finset J) :
    cost₀ (s ∪ t) + cost₀ (s ∩ t) ≤ cost₀ s + cost₀ t := by
  simp only [Finset.coe_inter,Finset.coe_union]
  exact log_cut_sub p d s t

end HeightGeometry.Cuts
