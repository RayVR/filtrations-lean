import IntegralTransport
import New.Lift.Pencil.Reduction

/-!
# Coordinate changes of limit bundle filtrations

Take representatives of finite degree. Composition and integral
transport hold at every step, hence also in the ultralimit.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped MatrixGroups NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K}

open MetricLatticeHom LimitBundleFiltration CatZeroCone.Ultralimit NumberField IsDedekindDomain

variable [Infinite K] {X : Type*} [CatZeroCone X] [WeightCone K M X]
  {Ω : LimitBundleFiltration X}

/-- Pullbacks compose on the limit cone for filtrations of finite degree. -/
theorem limit_comp (f g h : RationalMap K) (comp : ∀ᶠ s in cofinite, h s = f (g s))
    (finite : Ω.HasFiniteDegree) :
    Ω.pullback h = (Ω.pullback f).pullback g := by
  obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
  have left := represents_mapUltralimit (Subbundle.pullback h) rep
  have right := represents_mapUltralimit (Subbundle.pullback g)
    (represents_mapUltralimit (Subbundle.pullback f) rep)
  exact left.unique right fun n => RealFiltration.ext fun t =>
    pullback_comp f g h comp ((bound n).1.stepsIn t)

/-- A coordinate change and its inverse fix every subbundle of finite degree. -/
theorem inverse_subbundle (f g : RationalMap K) (comp : ∀ᶠ s in cofinite, f (g s) = s)
    {x : Subbundle M} (hx : x ∈ finiteDegree M) :
    x = Subbundle.pullback g (Subbundle.pullback f x) := by
  apply eq_of_le_of_val_le _ (by simp only [MetricLatticeHom.val_map,le_refl])
  apply le_of_inf_eq
  apply eq_of_le_of_val_le inf_le_left
  refine le_of_forall_nat_mul_le_add (c := x.quotientDegree) fun e => ?_
  have le := map_substitutionMatrix_sections_le e x f
  have sub : span (x.sections e) ≤ Subbundle.pullback g (Subbundle.pullback f x) := by
    refine le_trans (span_le_span ?_) ((preservesRank_substitution M g).le_induced
      ((gc_span_sections _ _ _).mpr le))
    filter_upwards [comp] with s eq
    rw [valuesAt_map_substitutionMatrix,valuesAt_map_substitutionMatrix,eq]
  calc
    _ = dim (x.sections e) + x.sectionDeficit e := by rw [sectionDeficit,add_sub_cancel]
    _ ≤ _ := add_le_add (dim_le_mul_val_span.trans
      (mul_le_mul_of_nonneg_left (val_mono (le_inf (span_sections_le ..) sub)) (Nat.cast_nonneg e)))
      (le_ciSup hx e)

/-- A change of coordinate followed by its inverse fixes the filtration. -/
theorem pullback_inverse (f g : RationalMap K) (comp : ∀ᶠ s in cofinite, f (g s) = s)
    (finite : Ω.HasFiniteDegree) :
    (Ω.pullback f).pullback g = Ω := by
  obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
  have right := represents_mapUltralimit (Subbundle.pullback g)
    (represents_mapUltralimit (Subbundle.pullback f) rep)
  exact (rep.unique right fun n => RealFiltration.ext fun t =>
    inverse_subbundle f g comp ((bound n).1.stepsIn t)).symm

/-- Projective linear changes of coordinates preserve the degree. -/
theorem mobius_degree (γ : GL (Fin 2) K) (finite : Ω.HasFiniteDegree) :
    (Ω.pullback (RationalMap.mobius γ)).degree = Ω.degree := by
  classical
  have back := ((finite.pullback (RationalMap.mobius γ)).degreeLE.pullback
    (RationalMap.mobius γ⁻¹)).degree_le
  have comp : ∀ᶠ s in cofinite, RationalMap.mobius γ (RationalMap.mobius γ⁻¹ s) = s :=
    Eventually.of_forall fun s => by simp
  rw [pullback_inverse _ _ comp finite] at back
  exact le_antisymm (by simpa using (finite.degreeLE.pullback (RationalMap.mobius γ)).degree_le)
    (by simpa using back)

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))
  {A : FiltrationCone F} {Ψ : LimitBundleFiltration A}

/-- Reduction intertwines the actions of an integral projective transformation
and its invertible reduction. -/
theorem limit_transport (T : Matrix (Fin 2) (Fin 2) (𝓞 F)) (G : GL (Fin 2) F)
    (H : GL (Fin 2) 𝔽̄_[𝔭.p]) (up : T.map (algebraMap (𝓞 F) F) = G.val)
    (down : T.map 𝔭.toResidue = H.val) (finite : Ψ.HasFiniteDegree) :
    𝔭.redBundleFiltration (Ψ.pullback (RationalMap.mobius G)) =
      (𝔭.redBundleFiltration Ψ).pullback (RationalMap.mobius H) := by
  obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
  let r := A.reductionAt 𝔭
  have left := represents_mapUltralimit r.subbundleHom
    (represents_mapUltralimit (Subbundle.pullback (RationalMap.mobius G)) rep)
  have right := represents_mapUltralimit (Subbundle.pullback (RationalMap.mobius H))
    (represents_mapUltralimit r.subbundleHom rep)
  exact left.unique right fun n => filtration_transport r T G H up down (bound n).1

end JetGeometry
