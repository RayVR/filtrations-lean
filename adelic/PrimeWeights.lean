import DepthSymmetry
import MarkedHeightOrbit
import HeightProjection

/-!
# A symmetry with all prime constraints

The regular component contains every weight of finite height.
Changing the action on the singular component therefore has
no effect on the value of the chosen witness.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "localAt" => (fun (g : ℕ → LocalPerm) (k : ℕ) =>
  GaussianModel.action X.toGaussianModel (Symmetry.ofLocalPerm (g k)))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "oddMap" => (act (fun _ => R))

variable {A D : X.M.Sub Unit} (h : IsCompl A D)
  (g : ℕ → LocalPerm) (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
local notation "ρ" => (relabelEquiv X g)
local notation "T" => (splitEquiv h t ht)
local notation "Φ" => (Equiv.trans ρ (Equiv.trans T (Equiv.symm ρ)))
variable (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (cong : ∃ m : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (m k : F))

/-- The original cone and the prescribed samples are fixed pointwise.
The marked norm and the pairings are invariant under simultaneous
change of the weights. Reductions agree for each individual weight. -/
def PreservesPrimeData (P : ℕ → X) (e : X ≃ X) : Prop :=
    (∀ y : X.M.Filtration, e (ofConst _ y) = ofConst _ y) ∧
      (∀ x ∈ closure (Set.range P), e x = x) ∧ IsConeEmbedding e ∧
      (∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X),
        ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖) ∧
      (∀ y x : X, ∀ v : HeightOneSpectrum (𝓞 F), v.pairing.pair (e y) (e x) = v.pairing.pair y x) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ∀ x : X, v.red (e x) = v.red x) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+),
        let r := ((X.lattices v).reduction n).subspaceHom (ι := Unit)
        ∀ x : X, r.mapUltralimit (e x) = r.mapUltralimit x) ∧
      (∀ x : X, singularPart (e x) = singularPart x) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) {q : ℕ → ℝ≥0} (positive : ∀ k, 0 < q k),
        Tendsto (fun k => (q k : ℝ)) (hyperfilter ℕ) atTop →
        ∀ y x : X, ((X.lattices v).pairing.atScales positive).pair (e y) (e x) =
          ((X.lattices v).pairing.atScales positive).pair y x)

include ha hd cong in
theorem prime_weights (P : ℕ → X)
    (fix : ∀ (a : F) (ha : a ≠ 0) (S : X.M.Sub Unit),
      (splitScale h a ha).app ((R).app S) = (R).app S)
    (const : ∀ y : X.M.Filtration, ρ (ofConst _ y) = oddMap (ofConst _ y))
    (marked : ∀ i, ρ (P i) = oddMap (P i)) :
    let e := regularAction Φ (conjugate_regular X h g t ht)
    PreservesPrimeData X P e := by
  let pres := conjugate_regular X h g t ht
  let e := regularAction Φ pres
  obtain ⟨original,list,_,mark⟩ := fixed_weights X h P g t ht fix const marked
  have marks {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X) :
      ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖ :=
    regular_marked Φ pres mark ν z
  have emb : IsConeEmbedding e := by
    apply weights_from_norms (p := Function.Embedding.refl (OnePoint F))
      (q := Function.Embedding.refl (OnePoint F))
    intro I _ ν z
    exact congrArg (· ^ 2) (marks ν z)
  refine ⟨fun y => regular_fixed Φ pres (original y),
    fun x mem => regular_fixed Φ pres (list x mem),emb,marks,?_,
    fun v => weight_residue ha hd h v g t ht cong,
    fun v n => weight_depth ha hd h v n (σ := RingHom.id _) (ℓ := algebraMap _ _) rfl g t ht cong,
    fun x => (regular_coordinates Φ pres x).2,?_⟩
  · exact fun y x v => conjugate_pairing X h g t ht ha hd cong v NNReal.factorial_pos
      tendsto_factorial_hyperfilter y x
  intro v q pos large
  exact conjugate_pairing X h g t ht ha hd cong v pos large

theorem prime_height_orbit (P : ℕ → X) :
    ∃ x : X, HeightLE x 0 ∧
      (∀ a : ℝ, 0 ≤ a → ∃ e : X ≃ X, PreservesPrimeData X P e ∧ ∀ b, HeightLE (e x) b ↔ a ≤ b) ∧
      ∃ e : X ≃ X, PreservesPrimeData X P e ∧ e x ∉ closure {u : X | ∃ b, HeightLE u b} := by
  obtain ⟨A,C,D,ha,hc,hd,g,ne,h,fix,_⟩ := independent_split X
  obtain ⟨r,original,marked⟩ := copy_weights X 1 P
  let x : X := ofConst (hyperfilter ℕ) (indicator C)
  have zero := (relabel_inverse_height X r x 0).mpr (indicator_zero_height hc)
  have reg := height_fixed zero
  refine ⟨(relabelEquiv X r).symm x,zero,?_,?_⟩
  · intro a pos
    obtain ⟨t,ht,cong,cost⟩ := every_split_height ha hc hd h g ne pos
    refine ⟨_,prime_weights X h r t ht ha hd cong P fix original marked,fun b => ?_⟩
    rw [regular_value _ _ reg]
    exact (conjugate_height X h r t ht x b).trans (cost b)
  obtain ⟨t,ht,cong,far⟩ := unbounded_split_height ha hc hd h g ne
  refine ⟨_,prime_weights X h r t ht ha hd cong P fix original marked,?_⟩
  rw [regular_value _ _ reg]
  exact conjugate_outside X h r t ht x far

end JetGeometry
