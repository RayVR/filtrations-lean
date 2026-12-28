import New.Model.Adelic.LocalPairing

/-!
# The price of a scalar on a subspace

If a fixed integral row equals n times another integral
row on a subspace, its image costs log n per dimension.
The equality need only hold on that subspace.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {X : AdelicModel F}
  {A C D S : X.M.Sub Unit}
variable {W : X.M.Sub ι}

omit [NumberField F] [Fintype ι] in
theorem residual_row (p q : Matrix Unit ι (𝓞 F)) (n : ℕ) :
    (p - (n : 𝓞 F) • q).mapAlgebraMap F = p.mapAlgebraMap F - (n : F) • q.mapAlgebraMap F := by
  ext
  simp [Matrix.mapAlgebraMap]

theorem divisible_row (hw : IsDefinableFrom X.steps W)
    (p q : Matrix Unit ι (𝓞 F)) (n : ℕ)
    (size : ∑ i, house (p () i : F) ≤ 1)
    (eq : ∀ x ∈ W, (p.mapAlgebraMap F).onTuples x =
      (n : F) • (q.mapAlgebraMap F).onTuples x) :
    X.boxDeg 0 W ≤ X.boxDeg 0 (W.infKer (p.mapAlgebraMap F)) +
      X.boxDeg 0 (W.map (p.mapAlgebraMap F)) - Real.log n * dim (W.map (p.mapAlgebraMap F)) + 1 := by
  classical
  let e := divisor (n : 𝓞 F)
  have van : W.map ((p - (n : 𝓞 F) • q).mapAlgebraMap F) = ⊥ := by
    refine le_bot_iff.mp ?_
    rintro _ hy
    obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
    apply Sub.mem_bot.mpr
    rw [residual_row,map_sub,_root_.map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      eq x hx,sub_self]
  have maps (v : HeightOneSpectrum (𝓞 F)) :
      p ∈ (X.lattices v).reesHom W 0 (RealFiltration.shift 0 (-(e v : ℝ))) := by
    let L := X.lattices v
    have z : p - (n : 𝓞 F) • q ∈ L.reesHom W 0 (RealFiltration.shift 0 (-(e v : ℝ))) := by
      simpa using L.mem_reesHom_of_map_le (S := W) (α := 0) (e := 0) (x := 0)
        (t := p - (n : 𝓞 F) • q) (c := (e v : ℝ)) (by rw [van]; exact bot_le)
    have m : (n : 𝓞 F) • q ∈ L.reesHom W 0 (RealFiltration.shift 0 (-(e v : ℝ))) := by
      simpa [e] using L.pow_smul_mem_reesHom (S := W) (t := q) (x := 0) (z := 0)
        L.mem_reesHom_self n 1
    simpa using add_mem z m
  have law := X.slope_inequality_row (s := e.support) hw .bot (l := 0) (r := p) (b := 0)
    (by simpa using size) (x := fun _ => 0) (z := fun v => RealFiltration.shift 0 (-(e v : ℝ)))
    (fun v _ => maps v)
  have orders : ∑ v ∈ e.support, v.normalizedLogNorm * (e v : ℝ) = Real.log n := by
    simp [e,← normalizedLogAbsNorm_eq_sum_of_subset]
  have zero (W : X.M.Sub ι) : X.lattices.pair e.support (indicator W) (fun _ => 0) = 0 := by
    simp [GlobalLattices.pair,Filtration.pi_zero,CatZeroCone.BusemannPairing.zero_right]
  have moved (V : X.M.Sub Unit) : X.lattices.pair e.support (indicator V)
      (fun v => RealFiltration.shift 0 (-(e v : ℝ))) = 0 - Real.log n * dim V := by
    rw [GlobalLattices.pair_indicator_shift_neg,orders]
    simp [GlobalLattices.pair,Filtration.pi_zero,CatZeroCone.BusemannPairing.zero_right]
  rw [adelicDeg_bot,add_zero] at law
  simp only [adelicDeg,zero,moved,add_zero,zero_mul] at law
  unfold Sub.map Sub.infKer
  linarith only [law]

open Tensor (mass)

theorem row_bound (X : AdelicModel F) {W : X.M.Sub ι}
    (hw : IsDefinableFrom X.steps W) {U : X.M.Sub Unit} (hu : IsDefinableFrom X.steps U)
    {p : Matrix Unit ι (𝓞 F)} {b : ℝ} (size : mass (p ()) ≤ b.exp) :
    X.boxDeg 0 W + X.boxDeg 0 U ≤
      X.boxDeg 0 (W.infComap (p.mapAlgebraMap F) U) +
      X.boxDeg 0 (W.mapSup (p.mapAlgebraMap F) U) +
      b * (dim (W.mapSup (p.mapAlgebraMap F) U) - dim U) + 1 := by
  have law := X.slope_inequality_row (s := ∅) hw hu (l := 0) (r := p) (b := b)
    (by simpa [mass] using size) (x := 0) (z := 0) (by simp)
  simpa [adelicDeg,GlobalLattices.pair] using law

private theorem sum_mass {p q : Matrix Unit ι (𝓞 F)}
    (hp : mass (p ()) ≤ 1) (hq : mass (q ()) ≤ 1) {n : ℕ} (pos : 0 < n) :
    mass ((p - (n : 𝓞 F) • q) ()) ≤ (Real.log n + 1).exp := by
  have e : 1 ≤ (n : ℝ) := by exact_mod_cast pos
  have h : mass ((p - (n : 𝓞 F) • q) ()) ≤ mass (p ()) + mass (((n : 𝓞 F) • q) ()) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => norm_sub_le _ _
  rw [mass_natCast_smul] at h
  rw [Real.exp_add,Real.exp_log (by positivity)]
  linarith only [hp,h,e,mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (n:ℝ)),
    mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (by positivity : 0 ≤ (n:ℝ))]

/-- A relation that holds on most of W still imposes a cost.
Each missing dimension can offset one dimension on which
the scalar occurs. The bound is uniform in the integer n. -/
theorem relation_price (X : AdelicModel F) (ι : Type) [Fintype ι] :
    ∃ B : ℝ, ∀ (W : X.M.Sub ι), IsDefinableFrom X.steps W →
    ∀ (p q : Matrix Unit ι (𝓞 F)), mass (p ()) ≤ 1 → mass (q ()) ≤ 1 →
    ∀ n : ℕ, 0 < n →
      let K := W.infKer ((p - (n : 𝓞 F) • q).mapAlgebraMap F)
      let V := K.infKer (p.mapAlgebraMap F)
      X.boxDeg 0 W + Real.log n * (2 * dim K - dim V - dim W) ≤ B := by
  obtain ⟨B,ub⟩ : ∃ B, ∀ S : X.M.Sub Unit, X.boxDeg 0 S ≤ B :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  obtain ⟨E,hu⟩ : ∃ E, ∀ S : X.M.Sub ι, X.boxDeg 0 S ≤ E :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  refine ⟨E+2*B+3,?_⟩
  intro W hw p q hp hq n pos K V
  let t := p - (n : 𝓞 F) • q
  let U := W.map (t.mapAlgebraMap F)
  let Z := K.map (p.mapAlgebraMap F)
  have hK : IsDefinableFrom X.steps K := hw.infComap _ .bot
  have first : X.boxDeg 0 W ≤ X.boxDeg 0 K + X.boxDeg 0 U +
      (Real.log n + 1) * dim U + 1 := by
    have h := row_bound X hw .bot (sum_mass hp hq pos)
    rw [boxDeg_bot,dim_bot,sub_zero,add_zero] at h
    exact h
  have second : X.boxDeg 0 K ≤ X.boxDeg 0 V + X.boxDeg 0 Z - Real.log n * dim Z + 1 := by
    refine divisible_row hK p q n hp fun x hx => ?_
    have zero := (Sub.mem_infKer.mp hx).2
    rw [residual_row,map_sub,_root_.map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at zero
    exact sub_eq_zero.mp zero
  have one : dim U ≤ 1 := by simpa using dim_mono (le_top (a := U))
  have rank : dim U + dim K = dim W := dim_map_add_dim_infKer _ _
  have rank' : dim Z + dim V = dim K := dim_map_add_dim_infKer _ _
  linarith only [first,second,hu V,ub U,ub Z,one,
    congrArg (Real.log n * ·) rank,congrArg (Real.log n * ·) rank']

end JetGeometry
