import MetricLevels

/-!
# How little the frame alone remembers

An additive isomorphism transports the entire diagram with
its three axes and diagonal. No compatibility with ring
multiplication is required.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {U V : Type*} [Dist U] [Dist V]
variable {R S : Type} [CommRing R] [CommRing S]

def triples (e : R ≃+ S) := e.prodCongr (e.prodCongr e)

def transport (e : R ≃+ S) : Sub R ≃o Sub S where
  toFun H := H.comap (triples e).symm.toAddMonoidHom
  invFun H := H.comap (triples e).toAddMonoidHom
  left_inv H := by
    ext x
    change (triples e).symm (triples e x) ∈ H ↔ x ∈ H
    rw [AddEquiv.symm_apply_apply]
  right_inv H := by
    ext x
    change triples e ((triples e).symm x) ∈ H ↔ x ∈ H
    rw [AddEquiv.apply_symm_apply]
  map_rel_iff' := by
    intro H J
    constructor
    · intro h x hx
      have z := @h (triples e x)
      change (triples e).symm (triples e x) ∈ H → (triples e).symm (triples e x) ∈ J at z
      rw [AddEquiv.symm_apply_apply] at z
      exact z hx
    exact AddSubgroup.comap_mono

theorem transport_index (e : R ≃+ S) (H : Sub R) : (transport e H).index = H.index :=
  AddSubgroup.index_comap_of_surjective H
    (f := (triples e).symm.toAddMonoidHom) (triples e).symm.surjective

theorem transport_frame (e : R ≃+ S) : Framed (transport e) := by
  have m (H : Sub R) (s t u : S) :
      (s,t,u) ∈ transport e H ↔ (e.symm s,e.symm t,e.symm u) ∈ H := Iff.rfl
  refine ⟨?_,?_,?_,?_⟩ <;> ext ⟨s,t,u⟩
  · simp [m,mem_X]
  · simp [m,mem_Y]
  · simp [m,mem_Z]
  simp [m,mem_D]

variable {M : Type} [Field M] [NumberField M]

def integers (eq : finrank ℚ L = finrank ℚ M) : 𝓞 L ≃+ 𝓞 M :=
  (LinearEquiv.ofFinrankEq (R := ℤ) (𝓞 L) (𝓞 M)
    (by rwa [RingOfIntegers.rank,RingOfIntegers.rank])).toAddEquiv

theorem transfer (e : 𝓞 L ≃+ 𝓞 M) (n : ℕ) :
    (congruence L n).toAddSubgroup.map e.toAddMonoidHom =
      (congruence M n).toAddSubgroup := by
  ext x
  rw [AddSubgroup.mem_map]
  change (∃ a ∈ congruence L n, e a = x) ↔ x ∈ congruence M n
  simp only [congruence,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨e u,by rw [← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul]⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,⟨e.symm v,rfl⟩,by rw [← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul,
    AddEquiv.apply_symm_apply]⟩

def additive (e : 𝓞 L ≃+ 𝓞 M) (n : ℕ) : Residues L n ≃+ Residues M n :=
  QuotientAddGroup.congr _ _ e (transfer e n)

end HeightGeometry.Coordinates
