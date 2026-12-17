import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.SeparatingElement
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartOfLocalization.ChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.ker_away_lift_eq_map {B A2 : Type*} [CommRing B] [CommRing A2] (ρ : B →+* A2) (b : B)
    (hb : IsUnit (ρ b)) (I : Ideal B) (hI : I ≤ RingHom.ker ρ)
    (h : ∀ y, ρ y = 0 → b * y ∈ I) :
    RingHom.ker (IsLocalization.Away.lift (S := Localization.Away b) b hb) =
      I.map (algebraMap B (Localization.Away b)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) z
    have hs := IsLocalization.mk'_spec (Localization.Away b) y s
    have hy : ρ y = 0 := by
      have := congrArg (IsLocalization.Away.lift (S := Localization.Away b) b hb) hs
      rw [map_mul, RingHom.mem_ker.mp hz, zero_mul, IsLocalization.Away.lift_eq] at this
      exact this.symm
    have hu : IsUnit (algebraMap B (Localization.Away b) (b * s)) :=
      IsLocalization.map_units (Localization.Away b)
        (⟨b * s, mul_mem (Submonoid.mem_powers b) s.2⟩ : Submonoid.powers b)
    have e : IsLocalization.mk' (Localization.Away b) y s * algebraMap B _ (b * s) =
        algebraMap B _ (b * y) := by
      rw [map_mul, map_mul, ← hs]; ring
    obtain ⟨u, hu'⟩ := hu
    have e2 : IsLocalization.mk' (Localization.Away b) y s =
        IsLocalization.mk' (Localization.Away b) y s * algebraMap B _ (b * s) * ↑u⁻¹ := by
      rw [← hu', Units.mul_inv_cancel_right]
    show IsLocalization.mk' (Localization.Away b) y s ∈ _
    rw [e2, e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h y hy))
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.Away.lift_eq]
    exact hI hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away {R S : Type*} [CommRing R] [CommRing S] (τ : R →+* S) (h1 : τ.FormallyEtale)
    (h2 : τ.EssFiniteType) (s : S) :
    ((algebraMap S (Localization.Away s)).comp τ).FormallyEtale ∧
      ((algebraMap S (Localization.Away s)).comp τ).EssFiniteType := by
  refine ⟨h1.comp ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartOfLocalization.essFiniteType_comp h2 ?_⟩
  · rw [RingHom.formallyEtale_algebraMap]
    exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  · rw [RingHom.essFiniteType_algebraMap]
    exact Algebra.EssFiniteType.of_isLocalization _ (Submonoid.powers s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_tensorProduct {R0 S S1 : Type*} [CommRing R0] [CommRing S] [CommRing S1] [Algebra R0 S] [Algebra R0 S1]
    [Algebra.FormallyEtale R0 S] [Algebra.EssFiniteType R0 S] {R : Type*} [CommRing R] (τ : R →+* S1)
    (h1 : τ.FormallyEtale) (h2 : τ.EssFiniteType) :
    ((algebraMap S1 (TensorProduct R0 S1 S)).comp τ).FormallyEtale ∧
      ((algebraMap S1 (TensorProduct R0 S1 S)).comp τ).EssFiniteType := by
  refine ⟨h1.comp ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartOfLocalization.essFiniteType_comp h2 ?_⟩
  · rw [RingHom.formallyEtale_algebraMap]; infer_instance
  · rw [RingHom.essFiniteType_algebraMap]; infer_instance

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
