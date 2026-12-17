import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredAtPrime
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_seminorm_centred_at_prime {Λ LL : Type u} [CommRing Λ] [Field LL] [Algebra Λ LL] [FaithfulSMul Λ LL] (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)
    (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ) (A₁ : Subalgebra Λ LL) (hfg : A₁.FG) (hfr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A₁) (q₁ : Ideal A₁) [hq : q₁.IsPrime]
    (hne : ∃ a ∈ q₁, (a : LL) ≠ 0) :
    ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ LL, w.R = ⊤ ∧ (∀ a : A₁, w.v a ≤ 1) ∧ ∀ a : A₁, w.v a < 1 ↔ a ∈ q₁ := by
  set N := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A₁ with hN
  have hNc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart N := (hNF hfg hfr).1
  have hle : A₁ ≤ N := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_normalization A₁
  letI : Algebra A₁ N := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral A₁ N := by
    constructor
    intro x
    let f : N →ₐ[A₁] LL := { toRingHom := N.val.toRingHom, commutes' := fun a => rfl }
    have hf : Function.Injective f := Subtype.val_injective
    refine (isIntegral_algHom_iff f hf).1 ?_
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_normalization_iff.1 x.2
  haveI : FaithfulSMul A₁ N := (faithfulSMul_iff_algebraMap_injective A₁ N).2 (fun a b h => by
    apply Subtype.ext; have := congrArg (fun x : N => (x : LL)) h; exact this)
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A₁) (S := N) q₁ ⊥
    (by intro a ha; simp only [Ideal.mem_comap, Ideal.mem_bot] at ha
        have : a = 0 := Subtype.ext (by have := congrArg Subtype.val ha; simpa using this)
        rw [this]; exact q₁.zero_mem)
  set R' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt N Q with hR'
  have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R' := ⟨N, hNc, Q, hQ, rfl⟩
  have hinc : ∀ a : A₁, (algebraMap A₁ N a : LL) = a := fun _ => rfl
  have hQiff : ∀ a : A₁, algebraMap A₁ N a ∈ Q ↔ a ∈ q₁ := fun a => by
    rw [← hQc, Ideal.mem_comap]
  have hUiff : ∀ a : A₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (a : LL) ↔ a ∉ q₁ := fun a => by
    rw [← hinc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff N Q (algebraMap A₁ N a), hQiff]
  obtain ⟨a₀, ha₀, ha₀0⟩ := hne
  have hne' : R' ≠ ⊤ := by
    intro htop
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (a₀ : LL) := ⟨by rw [htop]; exact Algebra.mem_top, ha₀0, by rw [htop]; exact Algebra.mem_top⟩
    exact (hUiff a₀).1 this ha₀
  obtain ⟨OV, hOV, hdvr, hdom⟩ := hVT.dvr hPt hne'
  obtain ⟨w, hwR, hwc, hwO⟩ := hVT.ofDvr hOV hdvr
  have hA₁O : ∀ a : A₁, (a : LL) ∈ OV := fun a =>
    hdom.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt N Q (hle a.2))
  refine ⟨w, hwR, fun a => (hwO _).1 (hA₁O a), fun a => ?_⟩
  rw [(hwc.2 _ (hA₁O a)).2]
  constructor
  · intro hnu
    by_contra hq'
    exact hnu (by
      have hU := (hUiff a).2 hq'
      exact ⟨hA₁O a, hU.2.1, hdom.1 hU.2.2⟩)
  · intro hq' hU
    have hnon : (a : LL) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt N Q (hle a.2), fun h => (hUiff a).1 h hq'⟩
    exact (hdom.2 hnon).2 hU

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredAtPrime
