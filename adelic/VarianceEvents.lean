import FixedEvents

/-!
# Events for the variance inside the model

For each Borel set of variances there is a complementary pair
in the flat. It has the prescribed dimension and every local
permutation fixes both summands.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
open ValuedModule ValuedLattice RealFiltration
  MetricLattice CompleteMetricLattice Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (closed : IsClosed (D : Set (A.M.Sub Unit))) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "v(" i ")" => (Finsupp.single i (1:ℝ))
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "readSite" => (fun ω (i : Site) => r(v(i)) ω)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "fixes(" g "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction Act(g)) X = X)
variable (law : Tower.FrameLaw A (rescaled ρ))
  {a : ℕ → Site} {q : ℝ≥0} (inj : Injective a) (size : ∀ i, SiteLaw.weight (a i) = q)
  (pos : 0 < q)
local notation "B(" a "," q ")" => (fun ω : Sites => varianceOf q (ω ∘ a))
local notation "observed(" a "," q ")" => (B(a,q) ∘ readSite)
local notation "V₀" => (SiteLaw.weight bit)
local notation "row₀" => (fun i : ℕ => ((2,i) : Site))
local notation "Z₀" => observed(row₀,V₀)
variable {S : Set ℝ≥0} (meas : MeasurableSet S)

theorem binary_weight : 0 < V₀ := by
  apply NNReal.coe_pos.mp
  change 0 < Real.log (PNat.val bit.1)
  norm_num
  exact Real.log_pos (by norm_num)

theorem binary_injective : Injective row₀ := fun _ _ e => (Prod.mk.inj e).2

include h inside law meas in
theorem variance_mass : P.real (Z₀ ⁻¹' S) = (ρ : Measure ℝ≥0).real S := by
  have e := variance_distribution ρ A h inside law binary_injective (fun i => rfl)
    binary_weight
  rw [Measure.real_def,Measure.real_def,← e,Measure.map_apply
    ((estimate_measurable row₀ V₀).comp (coord_measurable A h)) meas]

include h inside law closed top bot meas

theorem variance_fixed (g : LocalPerm) :
    ∃ X Y : A.M.Sub Unit, X ∈ D ∧ Y ∈ D ∧ fixes(g,X) ∧ fixes(g,Y) ∧
      E X =ᵐ[P] (Z₀ ⁻¹' S) ∧ E Y =ᵐ[P] (Z₀ ⁻¹' S)ᶜ := by
  obtain ⟨I,gi⟩ := g.eventually_mem_localPermsOn.exists
  let b : ℕ → Site := fun i => (2,(I.sup Prod.snd + 1) + i)
  have out (n) : b n ∉ I := by
    intro mem
    have le : (I.sup Prod.snd + 1) + n ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) mem
    omega
  have k := (variance_measurable V₀) meas
  obtain ⟨X,Y,x,y,e,f,r,s⟩ := fixed_statistic A h inside closed top bot g gi out k
  have inj : Injective b := fun _ _ e => Nat.add_left_cancel (Prod.mk.inj e).2
  have u := variance_independent_of_list ρ A h inside law inj (fun _ => rfl) binary_weight
    binary_injective (fun _ => rfl) binary_weight
  refine ⟨X,Y,x,y,e,f,?_,?_⟩
  · filter_upwards [r,u] with ω a d
    exact a.trans (show observed(b,V₀) ω ∈ S ↔ Z₀ ω ∈ S by rw [d])
  filter_upwards [s,u] with ω a d
  exact a.trans (not_congr (show observed(b,V₀) ω ∈ S ↔ Z₀ ω ∈ S by rw [d]))

theorem variance_event :
    ∃ X Y : A.M.Sub Unit, X ∈ D ∧ Y ∈ D ∧
      E X =ᵐ[P] (Z₀ ⁻¹' S) ∧ E Y =ᵐ[P] (Z₀ ⁻¹' S)ᶜ ∧
      X ⊓ Y = ⊥ ∧ X ⊔ Y = ⊤ ∧ dim X = (ρ : Measure ℝ≥0).real S ∧
      ∀ g : LocalPerm, fixes(g,X) ∧ fixes(g,Y) := by
  obtain ⟨X,Y,x,y,_,_,s,t⟩ := variance_fixed ρ A h inside closed top bot law meas 1
  have c : E Y =ᵐ[P] (E X)ᶜ := by
    filter_upwards [s,t] with ω a b
    exact b.trans (not_congr a.symm)
  obtain ⟨i,j⟩ := (h.complement_iff top bot (one G) x y).mp c
  refine ⟨X,Y,x,y,s,t,i,j,(h.mass x).symm.trans ((measureReal_congr s).trans
    (variance_mass ρ A h inside law meas)),fun g => ?_⟩
  obtain ⟨U,V,u,v,e,f,r,w⟩ := variance_fixed ρ A h inside closed top bot law meas g
  rw [h.faithful x u (s.trans r.symm),h.faithful y v (t.trans w.symm)]
  exact ⟨e,f⟩

end HeightGeometry.Frame
