import FrameHeight

/-!
# Isometries of the diagrams

The comparison at a finite level requires only a bijection
of the marks that preserves distances, the reference, the
frame and the input graphs. There is no ideal, ring map or
transition map in the comparison data.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {U V : Type*} [Dist U] [Dist V]
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι]

variable {C : Sub R → U} {B : Sub S → V}
  (oc : Ordered C) (ob : Ordered B) (e : Sub R ≃ Sub S)
  (top : e ⊤ = ⊤)
  (hd : ∀ H J, dist (C H) (C J) = dist (B (e H)) (B (e J)))

include oc ob top hd in
theorem preserve_order (H J : Sub R) : e H ≤ e J ↔ H ≤ J := by
  rw [← oc,← ob,Marks.precedes,Marks.precedes,hd,hd,hd,top]

include oc ob top hd in
theorem preserve_test (x : ι → R) (y : ι → S)
    (ex : e (X R) = X S) (ey : e (Y R) = Y S)
    (ez : e (Z R) = Z S) (ed : e (D R) = D S)
    (hs : ∀ i, e (line (x i)) = line (y i)) (m : ℕ) :
    test C x m = test B y m := by
  let f : Sub R ≃o Sub S := ⟨e,fun {a b} => preserve_order oc ob e top hd a b⟩
  have h : Framed f := ⟨ex,ey,ez,ed⟩
  have p : e (values (Ideal.span {Powers.probe x m})) =
      values (Ideal.span {Powers.probe y m}) := h.principal (h.probe hs m)
  have q : e (values (Ideal.span (range x))) =
      values (Ideal.span (range y)) := h.coordinates hs
  unfold test Marks.reading
  rw [hd,hd,top,p,q]

def Respects (C : Sub R → U) (B : Sub S → V) (x : ι → R) (y : ι → S) : Prop :=
  ∃ e : Sub R ≃ Sub S, e ⊤ = ⊤ ∧
    (∀ H J, dist (C H) (C J) = dist (B (e H)) (B (e J))) ∧
    e (X R) = X S ∧ e (Y R) = Y S ∧ e (Z R) = Z S ∧ e (D R) = D S ∧
    ∀ i, e (line (x i)) = line (y i)

theorem same_height {M : Type} [Field M] [NumberField M]
    {A : ∀ n, Level L n → U} {T : ∀ n, Level M n → V}
    (ha : Measures A) (ht : Measures T)
    {x : ι → 𝓞 L} {y : ι → 𝓞 M} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ᶠ n in atTop, Respects (A n) (T n) (reduce L n ∘ x) (reduce M n ∘ y)) :
    absLogHeight (Powers.liftTuple x) = absLogHeight (Powers.liftTuple y) := by
  refine tendsto_nhds_unique (ha.height hx) ((ht.height hy).congr' ?_)
  filter_upwards [depth_large.eventually h] with m hm
  obtain ⟨f,ft,fd,fx,fy,fz,fg,fs⟩ := hm
  exact (preserve_test (ha.1 _) (ht.1 _) f ft fd _ _ fx fy fz fg fs m).symm

end HeightGeometry.Coordinates
