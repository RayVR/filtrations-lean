import Filtrations.Geometry.FiniteTest

/-!
# The set of admissible fractions on a finite lattice

Each obstruction excludes an open interval. There are only finitely many
obstructions. Endpoints of an excluded interval may be zero or one.
-/

noncomputable section
open Set

namespace Filtrations

/-- A nonempty open interval inside the unit interval. -/
structure Gap where
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ lo
  lt : lo < hi
  le_one : hi ≤ 1

def Gap.covers (g : Gap) (u : ℝ) : Prop := g.lo < u ∧ u < g.hi

/-- Exclusion by at least one interval. Overlaps are allowed. -/
def Excluded (gaps : List Gap) (u : ℝ) : Prop := ∃ g ∈ gaps, g.covers u

private theorem gap_of_open {S : Set ℝ} (hn : S.Nonempty) (ho : IsOpen S)
    (hc : S.OrdConnected) (hb : S ⊆ Ioo 0 1) :
    ∃ g : Gap, ∀ u, g.covers u ↔ u ∈ S := by
  have hlo : ∀ u ∈ S, 0 ≤ u := fun u hu => (hb hu).1.le
  have hhi : ∀ u ∈ S, u ≤ 1 := fun u hu => (hb hu).2.le
  have int (u : ℝ) (hu : u ∈ S) : sInf S < u ∧ u < sSup S := by
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hu)
    obtain ⟨x,hax,hxu⟩ := exists_between ha
    obtain ⟨y,huy,hyb⟩ := exists_between hb
    have hx : x ∈ S := hab ⟨hax,hxu.trans hb⟩
    have hy : y ∈ S := hab ⟨ha.trans huy,hyb⟩
    exact ⟨(csInf_le ⟨0,hlo⟩ hx).trans_lt hxu, huy.trans_le (le_csSup ⟨1,hhi⟩ hy)⟩
  obtain ⟨x,hx⟩ := hn
  have him := int x hx
  refine ⟨⟨sInf S,sSup S,le_csInf ⟨x,hx⟩ hlo,him.1.trans him.2,csSup_le ⟨x,hx⟩ hhi⟩,?_⟩
  intro u
  refine ⟨fun hu => ?_,int u⟩
  obtain ⟨a,ha,hau⟩ := exists_lt_of_csInf_lt (s := S) ⟨x,hx⟩ hu.1
  obtain ⟨b,hb,hub⟩ := exists_lt_of_lt_csSup (s := S) ⟨x,hx⟩ hu.2
  exact hc.out ha hb ⟨hau.le,hub.le⟩

variable {L : Type*} [Lattice L] [BoundedOrder L]

namespace Cell

private theorem value_between {u v w : ℝ} (huw : u ≤ w) (hwv : w ≤ v)
    (p q : ℝ × ℝ) (hu : value u p < value u q) (hv : value v p < value v q) :
    value w p < value w q := by
  unfold value at *
  rcases le_total (q.1-q.2) (p.1-p.2) with h | h
  · linarith [mul_nonneg (sub_nonneg.mpr hwv) (sub_nonneg.mpr h)]
  · linarith [mul_nonneg (sub_nonneg.mpr huw) (sub_nonneg.mpr h)]

def region (t : Cell L) (A B : Flag L) : Set ℝ := Ioo 0 1 ∩ {u | t.Occurs A B u}

theorem connected (t : Cell L) (A B : Flag L) : (t.region A B).OrdConnected := by
  constructor
  intro u hu v hv w hw
  exact ⟨⟨hu.1.1.trans_le hw.1,hw.2.trans_lt hv.1.2⟩,
    fun i j => value_between hw.1 hw.2 _ _ (hu.2 i j) (hv.2 i j)⟩

variable [Fintype L]

instance : Finite (Cell L) := Finite.of_surjective
  (fun z : L × L × Finset L => (⟨z.1,z.2.1,z.2.2⟩ : Cell L))
  (fun t => ⟨(t.x,t.y,t.upper),rfl⟩)

theorem region_open (t : Cell L) (A B : Flag L) : IsOpen (t.region A B) := by
  classical
  apply isOpen_Ioo.inter
  simp only [Occurs, setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  have hv (p : ℝ × ℝ) : Continuous (fun u => value u p) :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  exact isOpen_lt (hv _) (hv _)

end Cell

namespace Rank

variable (h : Rank L)

/-- The list specifies the open complement of the admissible fractions. -/
def Spectrum (A B : Flag L) (gaps : List Gap) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → (h.Admits A B u ↔ ¬ Excluded gaps u)

theorem finite_gaps [Fintype L] (A B : Flag L) :
    ∃ gaps : List Gap, h.Spectrum A B gaps := by
  classical
  let T := {t : Cell L // t.Bad h A B ∧ (t.region A B).Nonempty}
  letI : Fintype T := Fintype.ofFinite T
  have hex (t : T) : ∃ g : Gap, ∀ u, g.covers u ↔ u ∈ t.val.region A B :=
    gap_of_open t.property.2 (t.val.region_open A B) (t.val.connected A B) inter_subset_left
  choose g hg using hex
  refine ⟨Finset.univ.toList.map g, fun u hu hu' => ?_⟩
  rw [← not_iff_not, h.forbidden_iff A B hu (sub_pos.mpr hu'), not_not]
  constructor
  · rintro ⟨t,hb,ho⟩
    have hm : u ∈ t.region A B := ⟨⟨hu,hu'⟩,ho⟩
    let i : T := ⟨t,hb,u,hm⟩
    exact ⟨g i,List.mem_map.mpr ⟨i,by simp,rfl⟩,(hg i u).mpr hm⟩
  · rintro ⟨z,hz,hg'⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨i.val,i.property.1,((hg i u).mp hg').2⟩

end Rank
end Filtrations
