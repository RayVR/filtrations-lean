import Filtrations.Geometry.ThreeLevels
import Filtrations.Geometry.Spectrum

/-!
# A pair that excludes one interval

Each side has a coarse observation of rank c and a finer one of rank 2c.
The finer observations have overlap c and trivial meet. The lengths
of the two coarse layers determine which fractions remain possible.
-/

noncomputable section
namespace Filtrations
variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Rank data of the eight-cycle example, in arbitrary units. -/
structure CycleData (h : Rank L) (s x t y : L) (c : ℝ) : Prop where
  pos : 0 < c
  sx : s ≤ x
  ty : t ≤ y
  common : x ⊓ y = ⊥
  hs : h s = c
  ht : h t = c
  hx : h x = 2*c
  hy : h y = 2*c
  hst : h (s ⊔ t) = 2*c
  hxt : h (x ⊔ t) = 3*c
  hsy : h (s ⊔ y) = 3*c
  hxy : h (x ⊔ y) = 3*c

namespace CycleData
variable {h : Rank L} {s x t y : L} {c : ℝ} (f : CycleData h s x t y c)
variable {d r e q u v : ℝ}
include f

theorem swap : CycleData h t y s x c :=
  ⟨f.pos, f.ty, f.sx, (inf_comm ..).trans f.common, f.ht, f.hs, f.hy, f.hx,
    by rw [sup_comm, f.hst], by rw [sup_comm, f.hsy], by rw [sup_comm, f.hxt],
    by rw [sup_comm, f.hxy]⟩

theorem xx (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.band s x hd hr) = (d^2+r^2)*c := by
  rw [h.band_self f.sx hd hr hrd, f.hs, f.hx]
  ring

theorem xy (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (he : 0 < e) (hq : 0 < q) (hqe : q ≤ e) :
    h.pairing (Flag.band s x hd hr) (Flag.band t y he hq) = r*q*c := by
  simp only [h.pairing_band f.sx hd hr hrd, h.pairing_band_right f.ty he hq hqe,
    h.pairing_single, Rank.overlap, f.hs, f.ht, f.hx, f.hy, f.hst, f.hxt, f.hsy, f.hxy]
  ring

theorem first (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.single s) = d*c := by
  rw [h.pairing_band f.sx hd hr hrd, h.pairing_single, h.pairing_single,
    h.overlap_self, h.overlap_comm x s, h.overlap_of_le f.sx, f.hs]
  ring

theorem second (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.single x) = (d+r)*c := by
  rw [h.pairing_band f.sx hd hr hrd, h.pairing_single, h.pairing_single,
    h.overlap_self, h.overlap_of_le f.sx, f.hs, f.hx]
  ring

theorem opposite_first (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.single t) = 0 := by
  simp only [h.pairing_band f.sx hd hr hrd,h.pairing_single,Rank.overlap,
    f.hs, f.ht, f.hx, f.hst, f.hxt]
  ring

theorem opposite_second (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.single y) = r*c := by
  simp only [h.pairing_band f.sx hd hr hrd,h.pairing_single,Rank.overlap,
    f.hs, f.hy, f.hx, f.hsy, f.hxy]
  ring

theorem both_first (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.single (s ⊔ t)) = d*c := by
  rw [h.pairing_band f.sx hd hr hrd, h.pairing_single, h.pairing_single,
    h.overlap_of_le le_sup_left, Rank.overlap, ← sup_assoc, sup_eq_left.mpr f.sx,
    f.hs, f.hx, f.hst, f.hxt]
  ring

theorem full (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band s x hd hr) (Flag.single (x ⊔ y)) = (d+r)*c := by
  rw [h.pairing_band f.sx hd hr hrd, h.pairing_single, h.pairing_single,
    h.overlap_of_le (f.sx.trans le_sup_left), h.overlap_of_le le_sup_left, f.hs, f.hx]
  ring

private theorem interpolate (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (he : 0 < e) (hq : 0 < q) (hqe : q ≤ e) (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (C : Flag L)
    (hc : h.pairing C C = ((u*d)^2+(v*e)^2+(u*r+v*q)^2)*c)
    (ha : h.pairing (Flag.band s x hd hr) C = (d*(u*d)+r*(u*r+v*q))*c)
    (hb : h.pairing (Flag.band t y he hq) C = (e*(v*e)+q*(u*r+v*q))*c) :
    h.Between (Flag.band s x hd hr) (Flag.band t y he hq) C u v := by
  apply h.between_of_balance _ _ _ hu hv hs
  unfold Rank.square
  rw [f.xx hd hr hrd, f.swap.xx he hq hqe, f.xy hd hr hrd he hq hqe,hc,ha,hb,
    show v = 1-u by linarith]
  ring

/-- The first flag has the longer scaled support. The middle value changes
when the sum of the two fine cutoffs passes the second support endpoint. -/
theorem exists_left (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (he : 0 < e) (hq : 0 < q) (hqe : q ≤ e) (hu : 0 < u) (hv : 0 < v) (hs : u+v=1)
    (hed : v*e ≤ u*d) (hm : u*r+v*q ≤ u*d) :
    ∃ C, h.Between (Flag.band s x hd hr) (Flag.band t y he hq) C u v := by
  have hD := mul_pos hu hd
  have hE := mul_pos hv he
  have hM := add_pos (mul_pos hu hr) (mul_pos hv hq)
  rcases le_total (u*r+v*q) (v*e) with hme | hem
  · have h1 : s ≤ s ⊔ t := le_sup_left
    have h2 := sup_le_sup f.sx f.ty
    refine ⟨Flag.triple s (s ⊔ t) (x ⊔ y) hD hE hM,
      f.interpolate hd hr hrd he hq hqe hu hv hs _ ?_ ?_ ?_⟩
    · rw [h.triple_self h1 h2 hD hE hM hed hme, f.hs, f.hst, f.hxy]
      ring
    · rw [h.pairing_triple_right h1 h2 hD hE hM hed hme,
        f.first hd hr hrd,f.both_first hd hr hrd,f.full hd hr hrd]
      ring
    · rw [h.pairing_triple_right h1 h2 hD hE hM hed hme,
        f.swap.opposite_first he hq hqe, sup_comm s t, sup_comm x y,
        f.swap.both_first he hq hqe,f.swap.full he hq hqe]
      ring
  · have h2 : x ≤ x ⊔ y := le_sup_left
    refine ⟨Flag.triple s x (x ⊔ y) hD hM hE,
      f.interpolate hd hr hrd he hq hqe hu hv hs _ ?_ ?_ ?_⟩
    · rw [h.triple_self f.sx h2 hD hM hE hm hem, f.hs, f.hx, f.hxy]
      ring
    · rw [h.pairing_triple_right f.sx h2 hD hM hE hm hem,
        f.first hd hr hrd,f.second hd hr hrd,f.full hd hr hrd]
      ring
    · rw [h.pairing_triple_right f.sx h2 hD hM hE hm hem,
        f.swap.opposite_first he hq hqe,f.swap.opposite_second he hq hqe,
        sup_comm x y,f.swap.full he hq hqe]
      ring

omit f in
private theorem scaled_top (hsx : s ≤ x) (hd : 0 < d) (hr : 0 < r) (hu : 0 < u) :
    (Flag.band s x hd hr).dilate u hu (u*r) = x := by
  rw [Flag.dilate_apply, mul_div_cancel_left₀ _ hu.ne', Flag.band_apply hsx _ _ hr,
    if_pos le_rfl]

omit f in
private theorem scaled_le (hsx : s ≤ x) (hd : 0 < d) (hr : 0 < r)
    (hu : 0 < u) {a : ℝ} (ha : 0 < a) : (Flag.band s x hd hr).dilate u hu a ≤ x := by
  rw [Flag.dilate_apply, Flag.band_apply hsx _ _ (div_pos ha hu)]
  split_ifs <;> first | exact hsx | exact le_rfl | exact bot_le

omit f in
private theorem scaled_bot (hsx : s ≤ x) (hd : 0 < d) (hr : 0 < r)
    (hrd : r ≤ d) (hu : 0 < u) {a : ℝ} (ha : u*d < a) :
    (Flag.band s x hd hr).dilate u hu a = ⊥ := by
  have hda : d < a/u := (lt_div_iff₀ hu).mpr (by rwa [mul_comm])
  rw [Flag.dilate_apply, Flag.band_apply hsx _ _ (hd.trans hda),
    if_neg (not_le.mpr (hrd.trans_lt hda)), if_neg (not_le.mpr hda)]

theorem exists_iff (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (he : 0 < e) (hq : 0 < q) (hqe : q ≤ e) (hu : 0 < u) (hv : 0 < v) (hs : u+v=1) :
    (∃ C, h.Between (Flag.band s x hd hr) (Flag.band t y he hq) C u v) ↔
      u*r+v*q ≤ max (u*d) (v*e) := by
  constructor
  · rintro ⟨C,hc⟩
    have hspl := (h.between_iff _ _ _ hu hv hs).mp hc
    by_contra! hn
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
    let m := u*r+v*q
    have hx : C m ≤ x := by
      obtain ⟨b,hb',hbm⟩ := exists_between hb
      have h1 := hspl.upper (sub_pos.mpr hbm) ((mul_pos hv he).trans hb')
        (show m-b+b=m by ring)
      rw [scaled_bot f.ty he hq hqe hv hb',sup_bot_eq] at h1
      exact h1.trans (scaled_le f.sx hd hr hu (sub_pos.mpr hbm))
    have hy : C m ≤ y := by
      obtain ⟨a,ha',ham⟩ := exists_between ha
      have h1 := hspl.upper ((mul_pos hu hd).trans ha') (sub_pos.mpr ham)
        (show a+(m-a)=m by ring)
      rw [scaled_bot f.sx hd hr hrd hu ha',bot_sup_eq] at h1
      exact h1.trans (scaled_le f.ty he hq hv (sub_pos.mpr ham))
    have h0 : C (u*r+v*q) = ⊥ := le_bot_iff.mp ((le_inf hx hy).trans_eq f.common)
    have hi := (hspl _ _ (mul_pos hu hr) (mul_pos hv hq)).1
    rw [scaled_top f.sx hd hr hu, scaled_top f.ty he hq hv,h0,
      h.conditional_of_common bot_le bot_le,h.bot,Rank.overlap,f.hx,f.hy,f.hxy] at hi
    linarith [f.pos]
  · intro hm
    rcases le_total (v*e) (u*d) with hle | hle
    · rw [max_eq_left hle] at hm
      exact f.exists_left hd hr hrd he hq hqe hu hv hs hle hm
    rw [max_eq_right hle,add_comm (u*r)] at hm
    obtain ⟨C,hC⟩ := f.swap.exists_left he hq hqe hd hr hrd hv hu (by linarith) hle hm
    refine ⟨C,?_,?_⟩
    · rw [h.distance_comm (Flag.band s x hd hr) (Flag.band t y he hq)]
      exact hC.2
    rw [h.distance_comm (Flag.band s x hd hr) (Flag.band t y he hq)]
    exact hC.1

/-- Any open interval, including one incident to an endpoint, can be the
entire set of excluded fractions. -/
theorem realize_gap_bounded (g : Gap) :
    ∃ A B, h.Spectrum A B [g] ∧ (∀ z > 2, A z = ⊥) ∧ (∀ z > 2, B z = ⊥) := by
  have hr : 0 < 1-g.lo := sub_pos.mpr (g.lt.trans_le g.le_one)
  have hq : 0 < g.hi := g.nonneg.trans_lt g.lt
  have hd : 0 < (1-g.lo)+(1-g.hi) := add_pos_of_pos_of_nonneg hr (sub_nonneg.mpr g.le_one)
  have he : 0 < g.hi+g.lo := add_pos_of_pos_of_nonneg hq g.nonneg
  have hrd : 1-g.lo ≤ (1-g.lo)+(1-g.hi) := le_add_of_nonneg_right (sub_nonneg.mpr g.le_one)
  have hqe : g.hi ≤ g.hi+g.lo := le_add_of_nonneg_right g.nonneg
  have hA : ∀ z > 2, Flag.band s x hd hr z = ⊥ := by
    intro z hz
    rw [Flag.band_apply f.sx _ _ (by linarith : 0 < z),if_neg (by linarith [g.nonneg]),
      if_neg (by linarith [g.nonneg,g.lt])]
  have hB : ∀ z > 2, Flag.band t y he hq z = ⊥ := by
    intro z hz
    rw [Flag.band_apply f.ty _ _ (by linarith : 0 < z),if_neg (by linarith [g.le_one]),
      if_neg (by linarith [g.le_one,g.lt])]
  refine ⟨Flag.band s x hd hr,Flag.band t y he hq,fun u hu hu' => ?_,hA,hB⟩
  have hv := sub_pos.mpr hu'
  rw [Rank.Admits, f.exists_iff hd hr hrd he hq hqe hu hv (by ring)]
  simp only [Excluded,List.mem_singleton,exists_eq_left,Gap.covers,← not_lt,max_lt_iff]
  apply not_congr
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem realize_gap (g : Gap) : ∃ A B, h.Spectrum A B [g] := by
  obtain ⟨A,B,hg,_⟩ := f.realize_gap_bounded g
  exact ⟨A,B,hg⟩

end CycleData
end Filtrations
