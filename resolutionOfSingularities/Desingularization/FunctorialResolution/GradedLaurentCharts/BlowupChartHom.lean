import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupChartHom
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_blowupChart_hom {A U : Type u} [CommRing A] [IsDomain A] [CommRing U] [IsDomain U] (ψ : A →+* U)
    (hψ : Function.Injective ψ) (I : Ideal A) (b : A) (hb : b ≠ 0) (hgen : ∀ a ∈ I, ∃ x, ψ a = ψ b * x) :
    ∃ β : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I b →+* U, Function.Injective β ∧ (∀ a, β (algebraMap A _ a) = ψ a) ∧
      ∀ a (ha : algebraMap A (Localization.Away b) a * IsLocalization.Away.invSelf b ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I b),
        ψ b * β ⟨_, ha⟩ = ψ a := by
  classical
  let L := FractionRing U
  let lU : U →+* L := algebraMap U L
  have hlU : Function.Injective lU := IsFractionRing.injective U L
  let κ : A →+* L := lU.comp ψ
  have hκ : Function.Injective κ := hlU.comp hψ
  have hκb : IsUnit (κ b) := by
    rw [isUnit_iff_ne_zero]
    intro h
    exact hb (hκ (by rw [h, map_zero]))
  let lAb : Localization.Away b →+* L := IsLocalization.Away.lift b hκb
  have hAb : ∀ a, lAb (algebraMap A _ a) = κ a := IsLocalization.Away.lift_eq b hκb
  have hinv : κ b * lAb (IsLocalization.Away.invSelf b) = 1 := by
    rw [← hAb, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hAbinj : Function.Injective lAb := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers b)
    intro x hx
    rw [hAb] at hx
    have : x = 0 := hκ (by rw [hx, map_zero])
    rw [this, map_zero]
  let lB : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I b →+* L := lAb.comp (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I b).val.toRingHom
  have hBinj : Function.Injective lB := hAbinj.comp Subtype.val_injective
  have hrange : ∀ x : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I b, lB x ∈ lU.range := by
    rintro ⟨x, hx⟩
    change lAb x ∈ lU.range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨t, ht⟩ := hgen a ha
      refine ⟨t, ?_⟩
      rw [map_mul, hAb]
      change lU t = lU (ψ a) * _
      rw [ht, map_mul]
      change lU t = κ b * lU t * _
      rw [mul_comm (κ b), mul_assoc, hinv, mul_one]
    | algebraMap a => exact ⟨ψ a, (hAb a).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy
  let E := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hlU)
  let β : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart I b →+* U := E.symm.toRingHom.comp (lB.codRestrict lU.range hrange)
  have hβ : ∀ x, lU (β x) = lB x := by
    intro x
    change lU (E.symm ⟨lB x, hrange x⟩) = lB x
    rw [RingEquiv.ofLeftInverse_symm_apply]
    exact Function.invFun_eq (hrange x)
  refine ⟨β, ?_, ?_, ?_⟩
  · intro x y h
    apply hBinj
    rw [← hβ, ← hβ, h]
  · intro a
    apply hlU
    rw [hβ]
    exact hAb a
  · intro a ha
    apply hlU
    rw [map_mul, hβ]
    change κ b * lAb (algebraMap A _ a * IsLocalization.Away.invSelf b) = κ a
    rw [map_mul, hAb, mul_comm (κ a), ← mul_assoc, hinv, one_mul]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupChartHom
