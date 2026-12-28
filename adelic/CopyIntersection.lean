import CopyIntervals

/-!
# A positive step of the other copy meets the quotient

Let V be a proper subspace of S inside a positive step.
If each copy of that step missed S modulo V, finite joins
of copies would still miss it. Each extra copy would add
at least dim S minus dim V to a rank bounded by one.
The proof uses no probabilistic independence of the ranks.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
open MetricLattice CompleteMetricLattice
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "F₀(" w "," b ")" => (RealFiltration.step (GaussianModel.filtration X.toGaussianModel w) b)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)
variable {S V : X.M.Sub Unit} {u : PartitionProfile} {b : ℝ}

theorem copy_intersection (pos : 0 < b) (inside : S ≤ F₀(u,b)) (gap : dim V < dim S) :
    ∃ w : PartitionProfile, ¬ (R).app S ⊓ (L).app F₀(w,b) ≤ (R).app V := by
  obtain ⟨v,opp⟩ := profile_opposite X.toGaussianModel u
  let P := F₀(u,b)
  let Q := F₀(v,-b)
  by_contra! miss
  have grow (n : ℕ) : ∃ T : X.M.Sub Unit, n * (dim S - dim V) ≤ dim T ∧
      ∀ σ : Symmetry, (R).app S ⊓ (L).app ((X.action σ).app T) ≤ (R).app V := by
    induction n with
    | zero =>
      refine ⟨⊥,by simp [dim_bot],?_⟩
      intro σ
      rw [Reduction.app_bot,Reduction.app_bot,inf_bot_eq]
      exact bot_le
    | succ n ih =>
      obtain ⟨T,wide,old⟩ := ih
      refine ⟨(R).app P ⊔ (L).app T,?_,?_⟩
      · have overlap : (R).app S ⊓ (L).app T ≤ (R).app V := by
          simpa using old 1
        have inc : (R).app S ⊔ (L).app T ≤ (R).app P ⊔ (L).app T :=
          sup_le_sup ((R).isLax.monotone inside) le_rfl
        have cap := val_sup_add_val_inf ((R).app S) ((L).app T)
        rw [Nat.cast_succ]
        linarith only [cap,dim_mono overlap,dim_mono inc,wide,(R).dim_app S,
          (R).dim_app V,(L).dim_app T]
      intro σ
      rw [Hom.app_sup,Hom.app_sup]
      let τ := σ * Symmetry.copy 1
      have left : (X.action τ).app P = (X.action σ).app ((R).app P) := by
        unfold τ
        rw [_root_.map_mul]
        rfl
      have right : (X.action τ).app Q = (X.action σ).app ((R).app Q) := by
        unfold τ
        rw [_root_.map_mul]
        rfl
      have sp := moved_split X opp pos τ
      dsimp only at sp
      rw [left,right] at sp
      let J := (X.action σ).app ((L).app T)
      have both : (L).app J =
          parts((L).app J,(L).app ((X.action σ).app ((R).app P)),
            (L).app ((X.action σ).app ((R).app Q))) := by
        have each := (reverse_split X opp pos).2 T
        exact (congrArg (fun Z => (L).app ((X.action σ).app Z)) each).trans
          (by simp only [Hom.app_sup,Hom.app_inf,J,P,Q])
      rw [split_modular sp.1 (sp.2 S) both]
      refine sup_le ?_ ?_
      · have hit := miss (τ • u)
        rw [← X.symmetry_smul_filtration] at hit
        change (R).app S ⊓ (L).app ((X.action τ).app P) ≤ _ at hit
        rwa [left] at hit
      have prev := old (σ * Symmetry.copy 0)
      rw [_root_.map_mul] at prev
      exact prev
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (dim S - dim V))
  obtain ⟨T,rank,_⟩ := grow n
  have cap : dim T ≤ 1 := by simpa [dim_top] using dim_mono (le_top (a := T))
  exact ((div_lt_iff₀ (sub_pos.mpr gap)).mp hn).not_ge (rank.trans cap)

end JetGeometry
