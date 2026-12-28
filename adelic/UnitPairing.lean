import UnitProjection

/-!
# A bounded change in the local pairing

For a probe bounded by B the error is at most
16 B times a common bound for the two row defects.
A local unit needs only the index of the addition row.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix PlaceModule
  RealFiltration MetricLattice CatZeroCone Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {F : Type} [Field F] {G : GaussianModel F}
  {v : HeightOneSpectrum (𝓞 F)} (L : LocalLattices G v)
  {A D : G.M.Sub Unit} (h : IsCompl A D)

local notation "row" => (scaleRow (1 : 𝓞 F))
local notation "C" => (Sub.directSum A D)
local notation "K" => (PlaceModule.IntegralStructure.index (LocalLattices.toIntegralStructure L)
  row C)
variable (finite : L.HasFiniteIndex (scaleRow (1 : 𝓞 F)) (A.directSum D))
  {t : 𝓞 F} {E : ℝ} (addBound : L.index (scaleRow (1 : 𝓞 F)) (A.directSum D) ≤ E)
  (loss : ∀ m : ℕ+, ((m : ℕ) : ℝ) * (val ((L.reduction m).app (A.directSum D)) -
    val (((L.reduction m).app (A.directSum D)).map (scaleRow t))) ≤ E)
  (pos : (t : F) ≠ 0)
local notation "j" => (splitScale h (t : F) pos)
local notation "φ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction j))

variable (S : G.M.Sub Unit) (x y : G.M.Filtration)
local notation "β" => (FiltrationPairing.toBusemannPairing
  (PlaceModule.IntegralStructure.pairing (ι := Unit) (LocalLattices.toIntegralStructure L)))

include h finite addBound loss in
theorem row_indicator {R : ℝ} (b : x.IsBounded R) :
    |(β).pair (indicator ((j).app S)) (x.map φ) - (β).pair (indicator S) x| ≤ 8 * E := by
  have lim (y x : G.M.Filtration) :=
    FiltrationPairing.tendsto_ofTower x y (fun n => (L.reduction n).subspaceHom)
      (fun n => L.place.adicFiltration (𝓞 F) Unit n)
  refine le_of_tendsto
    (((lim (indicator ((j).app S)) (x.map φ)).sub (lim (indicator S) x)).abs) ?_
  have large : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) (hyperfilter ℕ+) atTop :=
    tendsto_natCast_atTop_atTop.comp PNat.tendsto_hyperfilter_atTop
  filter_upwards [large.eventually (eventually_ge_atTop R)] with n hn
  exact row_level L h finite addBound loss pos n S x (b.mono hn)

theorem row_finite_flag {T : Type*} [CompleteMetricLattice T]
    (P : FiltrationPairing T 1) (f u : MetricLatticeHom T T)
    (x y : RealFiltration T) {B gap : ℝ} (nonneg : 0 ≤ B)
    (bound : y.IsBounded B) (fy : y.IsFinite)
    (test : ∀ S, |P.pair (indicator (u S)) (x.map u) -
      P.pair (indicator (f S)) (x.map f)| ≤ gap) :
    |P.pair (y.map u) (x.map u) - P.pair (y.map f) (x.map f)| ≤ 2 * B * gap := by
  let a (U : T) := P.pair (indicator (u U)) (x.map u)
  let c (U : T) := P.pair (indicator (f U)) (x.map f)
  have top : a ⊤ = c ⊤ := by
    unfold a c
    rw [u.map_top',f.map_top',P.pair_indicator_top,P.pair_indicator_top,mean_map,mean_map]
  have bot : a ⊥ = c ⊥ := by
    unfold a c
    rw [u.map_bot',f.map_bot',P.pair_indicator_bot,P.pair_indicator_bot]
  have eq (w : MetricLatticeHom T T) : P.pair (y.map w) (x.map w) =
      lovasz (fun S => P.pair (indicator (w S)) (x.map w)) y := by
    rw [P.eq_lovasz (fy.map _),lovasz_map]
  rw [eq,eq]
  exact abs_sub_le_iff.mpr
    ⟨bounded_lovasz_gap nonneg bound bound (fy.integrable_sub a) (fy.integrable_sub c)
      top bot (fun d => (abs_sub_le_iff.mp (test (y.step d))).1),
     bounded_lovasz_gap nonneg bound bound (fy.integrable_sub c) (fy.integrable_sub a)
      top.symm bot.symm (fun d => (abs_sub_le_iff.mp (test (y.step d))).2)⟩

theorem row_truncated_flag {T : Type*} [CompleteMetricLattice T]
    (P : FiltrationPairing T 1) (f u : MetricLatticeHom T T)
    (x y : RealFiltration T) (B : ℝ≥0) {gap : ℝ}
    (test : ∀ S, |P.pair (indicator (u S)) (x.map u) -
      P.pair (indicator (f S)) (x.map f)| ≤ gap) :
    |P.pair ((y.truncate B).map u) (x.map u) -
      P.pair ((y.truncate B).map f) (x.map f)| ≤ 2 * B * gap := by
  have closed : IsClosed {w : RealFiltration T |
      |P.pair ((w.truncate B).map u) (x.map u) -
        P.pair ((w.truncate B).map f) (x.map f)| ≤ 2 * B * gap} :=
    isClosed_le (by unfold RealFiltration.truncate; fun_prop) continuous_const
  refine dense_isFinite.induction (fun w fin => ?_) closed y
  obtain ⟨_,small,top,bot,mem⟩ := RealFiltration.IsFinite.exists_stepsIn fin
  exact row_finite_flag P f u x _ B.2 (isBounded_truncate w B)
    ((mem.truncate top bot B).isFinite small) test

include h finite addBound loss in
theorem row_probe {R : ℝ} (b : x.IsBounded R) (B : ℝ≥0) :
    |(β).pair ((y.truncate B).map φ) (x.map φ) - (β).pair (y.truncate B) x| ≤
      2 * B * (8 * E) := by
  let e : MetricLatticeHom (G.M.Sub Unit) (G.M.Sub Unit) :=
    ⟨BoundedOrderHom.id _,fun _ => rfl⟩
  have id (w : G.M.Filtration) : w.map e = w := RealFiltration.ext fun _ => rfl
  have step (T : G.M.Sub Unit) :
      (|(β).pair (indicator (φ T)) (x.map φ) - (β).pair (indicator (e T)) (x.map e)| ≤ 8 * E) := by
    rw [id]
    exact row_indicator L h finite addBound loss pos _ x b
  simpa only [id] using row_truncated_flag L.pairing e φ x y B step

end JetGeometry
