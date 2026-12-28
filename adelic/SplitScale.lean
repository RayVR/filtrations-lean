import New.Foundations.RankModule.Filtration

/-!
# Scalar action on one summand of a rank module

On A ⊕ D the map sends a + d to t a + d. A rank module
specifies which submodules of each power are subspaces.
The two block matrices below realize this action within
that family. Rank–nullity gives invariance of dimension.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice RealFiltration
namespace JetGeometry
variable {F : Type} [Field F] {M : RankModule F} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A C D : M.Sub Unit}

theorem split_sum (h : IsCompl A D) (x : ι → M.Carrier) :
    ∃ a ∈ A.pow ι, ∃ d ∈ D.pow ι, a + d = x := by
  have one (i : ι) : ∃ a ∈ A.toSubmodule, ∃ d ∈ D.toSubmodule, a + d = x i := by
    have all : (fun _ : Unit => x i) ∈ A ⊔ D := by rw [h.sup_eq_top]; simp
    obtain ⟨a,ha,d,hd,eq⟩ := Sub.mem_sup.mp all
    exact ⟨a (),Sub.mem_iff_toSubmodule.mp ha,d (),Sub.mem_iff_toSubmodule.mp hd,
      congrFun eq ()⟩
  choose a ha d hd eq using one
  exact ⟨a,Sub.mem_box.mpr ha,d,Sub.mem_box.mpr hd,funext eq⟩

theorem split_zero (h : IsCompl A D) {x : ι → M.Carrier} (ha : x ∈ A.pow ι)
    (hd : x ∈ D.pow ι) : x = 0 := by
  funext i
  have zero : (fun _ : Unit => x i) ∈ A ⊓ D :=
    Sub.mem_inf.mpr ⟨Sub.mem_box.mp ha i,Sub.mem_box.mp hd i⟩
  rw [h.inf_eq_bot,Sub.mem_bot] at zero
  exact congrFun zero ()

theorem subspace_smul {U : M.Sub ι} (s : F) {x} (hx : x ∈ U) : s • x ∈ U := by
  classical
  simpa using (Sub.mem_hom.mp (Submodule.smul_mem _ s (M.one_mem U)) _ hx)

theorem split_unique (h : IsCompl A D) {a b d e : ι → M.Carrier} (ha : a ∈ A.pow ι)
    (hb : b ∈ A.pow ι) (hd : d ∈ D.pow ι) (he : e ∈ D.pow ι)
    {t : F} (ht : t ≠ 0) (eq : t • a + d = t • b + e) : a = b ∧ d = e := by
  have sub : t • (a - b) = e - d := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm ..))
  have zero := split_zero h (subspace_smul t (sub_mem ha hb)) (by rw [sub]; exact sub_mem he hd)
  have same := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left ht)
  exact ⟨same,add_left_cancel (by simpa only [same] using eq : t • b + d = t • b + e)⟩

open Classical in
private def scaledSpace (A D : M.Sub Unit) (t : F) (U : M.Sub ι) : M.Sub ι :=
  let id₁ := (1 : Matrix ι ι F)
  (((A.pow ι).directSum (D.pow ι)).infComap (id₁.fromCols id₁) U).map
    ((t • id₁).fromCols id₁)

private theorem scaledSpace_mem {t : F} {U : M.Sub ι} {z : ι → M.Carrier} :
    z ∈ scaledSpace A D t U ↔
      ∃ a ∈ A.pow ι, ∃ d ∈ D.pow ι, a + d ∈ U ∧ t • a + d = z := by
  classical
  unfold scaledSpace
  simp only [Sub.mem_map,Sub.mem_infComap,Sub.mem_directSum,onTuples_fromCols,
    onTuples_one,_root_.map_smul,LinearMap.smul_apply]
  constructor
  · rintro ⟨x,⟨⟨ha,hd⟩,hx⟩,eq⟩
    exact ⟨_,ha,_,hd,hx,eq⟩
  rintro ⟨a,ha,d,hd,hx,eq⟩
  exact ⟨Sum.elim a d,⟨⟨ha,hd⟩,hx⟩,eq⟩

private theorem scaledSpace_rank (h : IsCompl A D) {t : F} (ht : t ≠ 0) (U : M.Sub ι) :
    dim (scaledSpace A D t U) = dim U := by
  classical
  let I := (1 : Matrix ι ι F)
  let V := ((A.pow ι).directSum (D.pow ι)).infComap (I.fromCols I) U
  have same (s : F) (hs : s ≠ 0) : dim (scaledSpace A D s U) = dim V := by
    have ker : V.infKer ((s • I).fromCols I) = ⊥ := by
      refine le_bot_iff.mp fun x hx => Sub.mem_bot.mpr ?_
      obtain ⟨both,hx⟩ := Sub.mem_infKer.mp hx
      obtain ⟨ha,hd⟩ := Sub.mem_directSum.mp (Sub.mem_infComap.mp both).1
      have eq : s • (x ∘ Sum.inl) + x ∘ Sum.inr = s • (0 : ι → M.Carrier) + 0 := by
        simpa [I,onTuples_fromCols] using hx
      obtain ⟨l,r⟩ := split_unique h ha (zero_mem _) hd (zero_mem _) hs eq
      funext i
      cases i with
      | inl j => exact congrFun l j
      | inr j => exact congrFun r j
    have rank := dim_map_add_dim_infKer ((s • I).fromCols I) V
    rw [ker,dim_bot,add_zero] at rank
    exact rank
  have id : scaledSpace A D 1 U = U := by
    refine Sub.ext fun x => scaledSpace_mem.trans ?_
    simp only [one_smul]
    constructor
    · rintro ⟨_,_,_,_,hx,rfl⟩
      exact hx
    obtain ⟨a,ha,d,hd,eq⟩ := split_sum h x
    exact fun hx => ⟨a,ha,d,hd,eq.symm ▸ hx,eq⟩
  exact (same t ht).trans ((same 1 one_ne_zero).symm.trans (congrArg dim id))

/-- Scale A by t and fix D. On each finite power the same
action applies to every coordinate. -/
def splitScale (h : IsCompl A D) (t : F) (ht : t ≠ 0) : M.Hom M where
  app := scaledSpace A D t
  val_sub U V := congrArg₂ (· - ·) (scaledSpace_rank h ht U) (scaledSpace_rank h ht V)
  app_infComap U r V := by
    refine Sub.ext fun z => ?_
    rw [scaledSpace_mem,Sub.mem_infComap,scaledSpace_mem,scaledSpace_mem]
    constructor
    · rintro ⟨a,ha,d,hd,hx,rfl⟩
      obtain ⟨hu,hv⟩ := Sub.mem_infComap.mp hx
      rw [map_add] at hv
      rw [map_add,_root_.map_smul]
      exact ⟨⟨a,ha,d,hd,hu,rfl⟩,_,Sub.mem_hom.mp (Sub.mem_pow_hom_pow r A) a ha,
        _,Sub.mem_hom.mp (Sub.mem_pow_hom_pow r D) d hd,hv,rfl⟩
    rintro ⟨⟨a,ha,d,hd,hu,rfl⟩,b,hb,e,he,hv,eq⟩
    rw [map_add,_root_.map_smul] at eq
    obtain ⟨rfl,rfl⟩ := split_unique h hb (Sub.mem_hom.mp (Sub.mem_pow_hom_pow r A) a ha)
      he (Sub.mem_hom.mp (Sub.mem_pow_hom_pow r D) d hd) ht eq
    exact ⟨a,ha,d,hd,Sub.mem_infComap.mpr ⟨hu,by rw [map_add]; exact hv⟩,rfl⟩

variable (h : IsCompl A D) {t : F} (ht : t ≠ 0)

theorem splitScale_mem {x : Unit → M.Carrier} :
    x ∈ (splitScale h t ht).app C ↔ ∃ a ∈ A, ∃ d ∈ D, a + d ∈ C ∧ t • a + d = x := by
  simpa only [Sub.pow_unit] using! scaledSpace_mem (A := A) (D := D) (t := t) (U := C) (z := x)

theorem splitScale_inverse (U : M.Sub ι) :
    (splitScale h t⁻¹ (inv_ne_zero ht)).app ((splitScale h t ht).app U) = U := by
  apply MetricLattice.eq_of_le_of_val_le
  · intro x hx
    obtain ⟨a,ha,d,hd,hy,rfl⟩ := scaledSpace_mem.mp hx
    obtain ⟨b,hb,e,he,hu,eq⟩ := scaledSpace_mem.mp hy
    have same : (1 : F) • (t • b) + e = (1 : F) • a + d := by simpa only [one_smul] using eq
    obtain ⟨rfl,rfl⟩ := split_unique h (subspace_smul t hb) ha he hd one_ne_zero same
    rwa [inv_smul_smul₀ ht]
  exact le_of_eq (by change dim U = dim _; rw [Reduction.dim_app,Reduction.dim_app])

/-- Every member of a flag through A is invariant. -/
theorem splitScale_fixed (nested : C ≤ A ∨ A ≤ C) : (splitScale h t ht).app C = C := by
  apply MetricLattice.eq_of_le_of_val_le
  · intro x outer
    obtain ⟨a,ha,d,hd,hx,rfl⟩ := (splitScale_mem h ht).mp outer
    rcases nested with left | right
    · have hd' : d ∈ A := by simpa using! sub_mem (left hx) ha
      have zero : d = 0 := Sub.mem_bot.mp (h.inf_eq_bot ▸ (Sub.mem_inf.mpr ⟨hd',hd⟩) :
        d ∈ (⊥ : M.Sub Unit))
      simp only [zero,add_zero] at hx ⊢
      exact subspace_smul t hx
    exact add_mem (subspace_smul t (right ha)) (by simpa using! sub_mem hx (right ha))
  exact le_of_eq (Reduction.dim_app _ _).symm

end JetGeometry
