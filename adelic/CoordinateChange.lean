import New.ModP.ParabolicBundle.Reduction

/-!
# Coordinate changes of subbundles

A projective linear transformation acts by a square matrix on
each space of sections. Composition of pullbacks can be checked
on generic values before passing to the closure.
-/
noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Matrix
open scoped MatrixGroups NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K}

/-- Values of a section after a square change of coordinates. -/
theorem values_subst (γ : GL (Fin 2) K) (s : OnePoint K) {e : ℕ} (L : M.Sub (Fin e)) :
    (L.map (substMatrix γ.val e)).valuesAt s = L.valuesAt (RationalMap.mobius γ s) := by
  let φ := RationalMap.mobius γ
  have coord : γ.val.toMvPolynomial = φ.coord := by
    funext i
    simp [φ,RationalMap.mobius,Matrix.toMvPolynomial,← MvPolynomial.C_mul_X_eq_monomial]
  obtain ⟨c,nz,ev⟩ := φ.exists_valueAt_bind₁ s
  have row : jetRow s e 0 * substMatrix γ.val e = (c^(e-1)) • jetRow (φ s) e 0 := by
    rw [jetRow,formRows_mul_substMatrix,coord]
    ext t i
    obtain ⟨n,rfl,form⟩ := isSection_monomials (A := K) i
    simp [jetRow,formRows,jetAt_frame,ev form]
  rw [Sub.valuesAt,Sub.map_map,row,Sub.map_smul_of_isUnit (pow_ne_zero _ nz).isUnit]

/-- The matrix for the inverse transformation gives a left inverse. -/
theorem dim_subst (γ : GL (Fin 2) K) {e : ℕ} (L : M.Sub (Fin e)) :
    dim (L.map (substMatrix γ.val e)) = dim L := by
  have ker : L.infKer (substMatrix γ.val e) = ⊥ := by
    refine bot_unique fun z h => Sub.mem_bot.mpr ?_
    have eq := (Sub.mem_infKer.mp h).2
    rw [← Matrix.onTuples_one (R := K) z,
      ← substMatrix_mul_eq_one (e := e) γ.mul_inv,Matrix.onTuples_mul,eq,_root_.map_zero]
  rw [← dim_map_add_dim_infKer (substMatrix γ.val e) L,ker,dim_bot,add_zero]

variable [Infinite K]

/-- The square substitution sends sections into sections of the pullback. -/
theorem sections_subst (γ : GL (Fin 2) K) (x : Subbundle M) (e : ℕ) :
    (x.sections e).map (substMatrix γ.val e) ≤
      (Subbundle.pullback (RationalMap.mobius γ) x).sections e := by
  apply (gc_span_sections e _ _).mp
  refine le_trans (span_le_span ?_)
    ((span_mono (map_substitutionMatrix_sections_le e x (RationalMap.mobius γ))).trans
      (span_sections_le ..))
  exact Eventually.of_forall fun s => by rw [values_subst,valuesAt_map_substitutionMatrix]

/-- The pullback of a composite equals the iterated pullback. Equality of
the maps at all but finitely many points suffices. -/
theorem pullback_comp (f g h : RationalMap K)
    (comp : ∀ᶠ s in cofinite, h s = f (g s)) {x : Subbundle M} (hx : x ∈ finiteDegree M) :
    Subbundle.pullback h x = Subbundle.pullback g (Subbundle.pullback f x) := by
  apply eq_of_le_of_val_le _ (by simp only [MetricLatticeHom.val_map,le_refl])
  refine ((preservesRank_substitution M h).induced_eq_iSup hx).trans_le (iSup_le fun e => ?_)
  have le := map_substitutionMatrix_sections_le e x f
  refine le_trans (span_le_span ?_) ((preservesRank_substitution M g).le_induced
    ((gc_span_sections _ _ _).mpr le))
  filter_upwards [comp] with s eq
  rw [valuesAt_map_substitutionMatrix,valuesAt_map_substitutionMatrix,
    valuesAt_map_substitutionMatrix,eq]

end JetGeometry
