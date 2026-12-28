import FrameLaw

/-!
# Place each coordinate in its own array

The column chosen in a row can depend on the site.
A permutation on each alphabet extends any finite
assignment of distinct sites of the right sizes.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Finset
namespace HeightGeometry.Frame

variable {I : Type} [Fintype I] {a b : I → Site}

private theorem extend_labels {L K : Type} [Finite K]
    (u v : K ↪ L) : ∃ σ : Equiv.Perm L, ∀ i, σ (u i) = v i := by
  classical
  let f := Equiv.ofInjective u u.injective
  let g := Equiv.ofInjective v v.injective
  let e := f.symm.trans g
  let : Finite ↥{x | x ∈ Set.range (⇑u)} := Finite.of_injective f.symm f.symm.injective
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self i)]
  change (e (f i)).val = _
  rw [show e (f i) = g (f.symm (f i)) from rfl,f.symm_apply_apply]
  rfl

theorem site_permutation (ha : Injective a) (hb : Injective b)
    (sizes : ∀ i, (a i).1 = (b i).1) :
    ∃ (s : Finset Site) (σ : ℕ+ → Equiv.Perm ℕ),
      (∀ i, Equiv.prodCongrRight σ (a i) = b i) ∧
      ∀ q l, (q,l) ∉ s → σ q l = l := by
  classical
  let s := (univ.image a) ∪ (univ.image b)
  have pick (q : ℕ+) : ∃ f : Equiv.Perm ℕ,
      (∀ i, (a i).1 = q → f (a i).2 = (b i).2) ∧ ∀ l, (q,l) ∉ s → f l = l := by
    let L := s.preimage (q, ·) (Prod.mk_right_injective q).injOn
    let J := {i : I // (a i).1 = q}
    have mk (x : I → Site) (inj : Injective x)
        (h : ∀ i : J, (x i).1 = q) (inside : ∀ i, x i ∈ s) :
        ∃ e : J ↪ L, ∀ i, (e i).val = (x i).2 := by
      have mem (i : J) : (x i).2 ∈ L := by
        apply mem_preimage.mpr
        change (q,(x i).2) ∈ s
        exact (congrArg (fun p : Site => p ∈ s)
          (show x i = (q,(x i).2) from Prod.ext (h i) rfl)).mp (inside i)
      refine ⟨⟨fun i => ⟨_,mem i⟩,?_⟩,fun _ => rfl⟩
      intro i j eq
      exact Subtype.ext (inj (Prod.ext ((h i).trans (h j).symm) (congrArg Subtype.val eq)))
    obtain ⟨u,eu⟩ := mk a ha (fun i => i.2) (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    obtain ⟨v,ev⟩ := mk b hb (fun i => (sizes i).symm.trans i.2)
      (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    obtain ⟨f,h⟩ := extend_labels u v
    refine ⟨Equiv.Perm.ofSubtype f,fun i hi => ?_,fun l hl =>
      Equiv.Perm.ofSubtype_apply_of_not_mem f (by simpa [L])⟩
    let j : J := ⟨i,hi⟩
    exact (congrArg (Equiv.Perm.ofSubtype f) (eu j).symm).trans
      ((Equiv.Perm.ofSubtype_apply_coe f (u j)).trans ((congrArg Subtype.val (h j)).trans (ev j)))
  choose σ h using pick
  exact ⟨s,σ,fun i => Prod.ext (sizes i) ((h _).1 i rfl),fun q => (h q).2⟩

theorem assigned (ha : Injective a) (hb : Injective b)
    (sizes : ∀ i, (a i).1 = (b i).1) (x : I → ℝ) :
    ∃ g : LocalPerm, g • ofCoeffs (∑ i, Finsupp.single (a i) (x i)) =
      ofCoeffs (∑ i, Finsupp.single (b i) (x i)) := by
  obtain ⟨s,σ,h,out⟩ := site_permutation ha hb sizes
  let π := Equiv.prodCongrRight σ
  let read : LocalPerm := ⟨(π.piCongrLeft Discrete.Symbol).symm,
    mem_localPerms (I := s) (fun ω _ hn => symbol_congr ω (out _ _ hn))
      (fun n _ => dependsOnFinite_apply (π n))⟩
  let ξ := ∑ i, Finsupp.single (a i) (x i)
  have eq : Finsupp.mapDomain π ξ = ∑ i, Finsupp.single (b i) (x i) := by
    change (Finsupp.lmapDomain ℝ ℝ π) ξ = _
    unfold ξ
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,h]
  refine ⟨read⁻¹,?_⟩
  rw [← eq]
  ext t ω ω'
  rw [smul_iff,inv_inv,ofCoeffs_iff,ofCoeffs_iff]
  constructor
  · intro eq n
    obtain ⟨m,rfl⟩ := π.surjective n
    rw [Finsupp.mapDomain_apply_of_injective π.injective]
    exact eq m
  intro eq n
  specialize eq (π n)
  rw [Finsupp.mapDomain_apply_of_injective π.injective] at eq
  exact eq

end HeightGeometry.Frame
