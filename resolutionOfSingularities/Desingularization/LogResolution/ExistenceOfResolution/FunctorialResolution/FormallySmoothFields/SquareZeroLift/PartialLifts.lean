import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLifts
universe u v

section

variable (p : ℕ) [hp : Fact p.Prime] (K : Type u) [Field K] [CharP K p]
  {B : Type v} [CommRing B] [CharP B p] (I : Ideal B) (hI : I ^ 2 = ⊥) (f : K →+* B ⧸ I)

include hI in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.pow_char_eq_zero_of_mem (a : B) (ha : a ∈ I) : a ^ p = 0 := by
  have h2 : a ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow ha 2
  rw [hI, Ideal.mem_bot] at h2
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [show p = 2 + (p - 2) by omega, pow_add, h2, zero_mul]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient : B ⧸ I →+* B :=
  Ideal.Quotient.lift I (frobenius B p) (fun a ha => by rw [frobenius_def]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.pow_char_eq_zero_of_mem p I hI a ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient_mk (b : B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient p I hI (Ideal.Quotient.mk I b) = b ^ p := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient, frobenius_def]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusLift : K →+* B := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient p I hI).comp f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mk_frobeniusLift (c : K) : Ideal.Quotient.mk I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusLift p K I hI f c) = f (c ^ p) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f c)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusLift, RingHom.comp_apply, ← hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusOfQuotient_mk, map_pow]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift where
  subfield : Subfield K
  pow_mem_subfield : ∀ c : K, c ^ p ∈ subfield
  lift : subfield →+* B
  lift_pow_char : ∀ c : K, lift ⟨c ^ p, pow_mem_subfield c⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusLift p K I hI f c
  mk_lift : ∀ y : subfield, Ideal.Quotient.mk I (lift y) = f y

variable {p K I hI f}

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.instPreorderPartialLift : Preorder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f) where
  le a b := ∃ h : a.subfield ≤ b.subfield, ∀ y : a.subfield, b.lift ⟨y, h y.2⟩ = a.lift y
  le_refl a := ⟨le_rfl, fun _ => rfl⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, fun y => by
    rw [← hab.2 y]
    exact hbc.2 ⟨y, hab.1 y.2⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.lift_eq_of_le {a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f} (h : a ≤ b) (x : K) (hx : x ∈ a.subfield) (hx' : x ∈ b.subfield) : b.lift ⟨x, hx'⟩ = a.lift ⟨x, hx⟩ :=
  h.2 ⟨x, hx⟩

variable (p K I hI f)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.basePartialLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLift p K I hI f :=
  let e : K ≃+* (frobenius K p).fieldRange :=
    RingEquiv.ofBijective (frobenius K p).rangeRestrictField
      ⟨fun a b h => (frobenius K p).injective (congrArg Subtype.val h), fun y => by
        obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp y.2
        exact ⟨c, Subtype.ext hc⟩⟩
  have he : ∀ c : K, ∀ h, e.symm ⟨c ^ p, h⟩ = c := fun c h => by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact Subtype.ext (by show c ^ p = frobenius K p c; rw [frobenius_def])
  { subfield := (frobenius K p).fieldRange
    pow_mem_subfield := fun c => RingHom.mem_fieldRange.mpr ⟨c, by rw [frobenius_def]⟩
    lift := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.frobeniusLift p K I hI f).comp e.symm.toRingHom
    lift_pow_char := fun c => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [he]
    mk_lift := fun y => by
      obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp y.2
      rw [frobenius_def] at hc
      have hy : y = ⟨c ^ p, hc ▸ y.2⟩ := Subtype.ext hc.symm
      rw [hy]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [he, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.mk_frobeniusLift] }

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.PartialLifts
