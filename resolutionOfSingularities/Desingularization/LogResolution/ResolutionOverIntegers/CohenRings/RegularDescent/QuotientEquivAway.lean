import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisAwayAppend
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

theorem exists_quotientEquiv_away {A : Type u} [CommRing A] (h0 : A) (B0 : Type u) [CommRing B0] [Algebra A B0]
    [IsLocalization.Away h0 B0] (f : A) {Rb : Type u} [CommRing Rb] (fb : Rb)
    (eb : Rb ⧸ Ideal.span {fb} ≃+* B0 ⧸ Ideal.span {algebraMap A B0 f}) (g : Rb) :
    ∃ a : A, (∀ P : Ideal A, a ∈ P → g ∈ correspondingIdeal eb.symm (P.map (algebraMap A B0))) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away (h0 * a) B],
        ∃ E : Localization.Away g ⧸ Ideal.span {algebraMap Rb (Localization.Away g) fb} ≃+*
            B ⧸ Ideal.span {algebraMap A B f},
          ∀ (y : Rb) (z : A), eb (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (algebraMap A B0 z) →
            E (Ideal.Quotient.mk _ (algebraMap Rb (Localization.Away g) y)) =
              Ideal.Quotient.mk _ (algebraMap A B z) := by
  classical
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (eb (Ideal.Quotient.mk _ g))
  obtain ⟨n, a, han⟩ := IsLocalization.Away.surj h0 b
  rw [← map_pow] at han
  have hu0 : IsUnit (algebraMap A B0 (h0 ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h0).pow n
  refine ⟨a, fun P haP => ?_, fun B _ _ _ => ?_⟩
  · rw [mem_correspondingIdeal, RingEquiv.symm_symm, ← hb]
    apply Ideal.mem_map_of_mem
    have h1 : b * algebraMap A B0 (h0 ^ n) ∈ P.map (algebraMap A B0) := han ▸ Ideal.mem_map_of_mem _ haP
    have h2 : b = b * algebraMap A B0 (h0 ^ n) * ((hu0.unit⁻¹ : B0ˣ) : B0) := by
      rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [h2]; exact Ideal.mul_mem_right _ _ h1
  let Rb1 := Localization.Away g
  let I0 : Ideal B0 := Ideal.span {algebraMap A B0 f}
  let J0 : Ideal Rb := Ideal.span {fb}
  let I1 : Ideal B := Ideal.span {algebraMap A B f}
  let J1 : Ideal Rb1 := Ideal.span {algebraMap Rb Rb1 fb}
  have huB : IsUnit (algebraMap A B (h0 * a)) := IsLocalization.Away.algebraMap_isUnit (h0 * a)
  have huh0 : IsUnit (algebraMap A B h0) := by
    rw [map_mul] at huB; exact isUnit_of_mul_isUnit_left huB
  have hua : IsUnit (algebraMap A B a) := by
    rw [map_mul] at huB; exact isUnit_of_mul_isUnit_right huB
  let ι : B0 →+* B := IsLocalization.Away.lift h0 huh0
  have hι : ∀ z : A, ι (algebraMap A B0 z) = algebraMap A B z := fun z => IsLocalization.lift_eq _ z
  let ιb : B0 ⧸ I0 →+* B ⧸ I1 := Ideal.quotientMap I1 ι (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hι]
    exact Ideal.mem_span_singleton_self _)
  let ρ : Rb ⧸ J0 →+* Rb1 ⧸ J1 := Ideal.quotientMap J1 (algebraMap Rb Rb1) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _)
  have hρ : ∀ y : Rb, ρ (Ideal.Quotient.mk J0 y) = Ideal.Quotient.mk J1 (algebraMap Rb Rb1 y) := fun y => rfl
  have hιb : ∀ w : B0, ιb (Ideal.Quotient.mk I0 w) = Ideal.Quotient.mk I1 (ι w) := fun w => rfl
  let φ0 : Rb →+* B ⧸ I1 := ιb.comp ((eb : Rb ⧸ J0 →+* B0 ⧸ I0).comp (Ideal.Quotient.mk J0))
  have hφ0 : ∀ y, φ0 y = ιb (eb (Ideal.Quotient.mk J0 y)) := fun y => rfl
  have hgu : IsUnit (φ0 g) := by
    rw [hφ0, ← hb, hιb]
    have h3 : ι b * algebraMap A B (h0 ^ n) = algebraMap A B a := by
      rw [← hι, ← map_mul, han, hι]
    have h4 : IsUnit (ι b) := by
      have h5 : IsUnit (ι b * algebraMap A B (h0 ^ n)) := h3 ▸ hua
      exact isUnit_of_mul_isUnit_left h5
    exact h4.map _
  let φ1 : Rb1 →+* B ⧸ I1 := IsLocalization.Away.lift g hgu
  have hφ1 : ∀ y, φ1 (algebraMap Rb Rb1 y) = φ0 y := fun y => IsLocalization.lift_eq _ y
  have hφ1f : ∀ w ∈ J1, φ1 w = 0 := by
    intro w hw
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    rw [map_mul, hφ1, hφ0, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self fb), map_zero, map_zero,
      mul_zero]
  let Φ : Rb1 ⧸ J1 →+* B ⧸ I1 := Ideal.Quotient.lift J1 φ1 hφ1f
  have hΦρ : ∀ w : Rb ⧸ J0, Φ (ρ w) = ιb (eb w) := by
    intro w
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [hρ]
    show φ1 (algebraMap Rb Rb1 y) = _
    rw [hφ1, hφ0]
  let ψA : A →+* Rb1 ⧸ J1 :=
    ρ.comp ((eb.symm : B0 ⧸ I0 →+* Rb ⧸ J0).comp ((Ideal.Quotient.mk I0).comp (algebraMap A B0)))
  have hψA : ∀ z, ψA z = ρ (eb.symm (Ideal.Quotient.mk I0 (algebraMap A B0 z))) := fun z => rfl
  have hψu : IsUnit (ψA (h0 * a)) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [hψA]; exact ((IsLocalization.Away.algebraMap_isUnit h0).map _).map _ |>.map _
    · rw [hψA, ← han, map_mul, map_mul, map_mul]
      refine IsUnit.mul ?_ ?_
      · rw [hb, RingEquiv.symm_apply_apply, hρ]
        exact (IsLocalization.Away.algebraMap_isUnit g).map _
      · exact ((hu0.map _).map _).map _
  let ψB : B →+* Rb1 ⧸ J1 := IsLocalization.Away.lift (h0 * a) hψu
  have hψB : ∀ z, ψB (algebraMap A B z) = ψA z := fun z => IsLocalization.lift_eq _ z
  have hψBf : ∀ w ∈ I1, ψB w = 0 := by
    intro w hw
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    rw [map_mul, hψB, hψA, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero,
      mul_zero]
  let Ψ : B ⧸ I1 →+* Rb1 ⧸ J1 := Ideal.Quotient.lift I1 ψB hψBf
  have hΨι : ∀ w : B0 ⧸ I0, Ψ (ιb w) = ρ (eb.symm w) := by
    have hext : Ψ.comp ιb = ρ.comp (eb.symm : B0 ⧸ I0 →+* Rb ⧸ J0) := by
      apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers h0)
      ext z
      simp only [RingHom.comp_apply]
      rw [hιb, hι]
      show ψB (algebraMap A B z) = _
      rw [hψB, hψA]
      rfl
    intro w; exact congrArg (fun F : B0 ⧸ I0 →+* Rb1 ⧸ J1 => F w) hext
  have hl : Ψ.comp Φ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext y
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← hρ, hΦρ, hΨι, RingEquiv.symm_apply_apply]
  have hr : Φ.comp Ψ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (h0 * a))
    ext z
    simp only [RingHom.comp_apply, RingHom.id_apply]
    show Φ (ψB (algebraMap A B z)) = _
    rw [hψB, hψA, hΦρ, RingEquiv.apply_symm_apply, hιb, hι]
  refine ⟨RingEquiv.ofRingHom Φ Ψ hr hl, fun y z hyz => ?_⟩
  show Φ (Ideal.Quotient.mk J1 (algebraMap Rb Rb1 y)) = _
  rw [← hρ, hΦρ, hyz, hιb, hι]

end PBasisLocalization
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
