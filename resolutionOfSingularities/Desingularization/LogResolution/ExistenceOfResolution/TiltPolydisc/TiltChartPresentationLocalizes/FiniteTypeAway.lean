import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.AwayLiftKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.LiftToField
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.FiniteTypeAway
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.algebraMap_localizationAway_finiteType {S' : Type u} [CommRing S'] (h : S') : (algebraMap S' (Localization.Away h)).FiniteType :=
  haveI := IsLocalization.Away.finitePresentation (S := Localization.Away h) h
  RingHom.finiteType_algebraMap.2 inferInstance

variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] {S' : Type u} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.spanIn_eq_of_le {A B : Subalgebra kb Kb} (hle : A ≤ B) {X Y : Set Kb} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A Y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn B X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn B Y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at h ⊢
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.span_span_of_le hle X, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.span_span_of_le hle Y, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_form_awayLift (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (R0 A' : Subalgebra kb Kb) (T : Finset Kb) (σ' : S' →+* A') (h : S')
    (hh0 : ((σ' h : A') : Kb) ≠ 0) (f₀ : Kb)
    (hbir : ∀ s' : S', ∃ (m : ℕ) (u a a₁ : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn A' u ∧ a ∈ R0 ∧ a₁ ∈ R0 ∧
      a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R0 ((Submodule.span R0 (T : Set Kb) ^ m : Submodule R0 Kb) : Set Kb) ∧
      a₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R0 ((Submodule.span R0 (T : Set Kb) ^ m : Submodule R0 Kb) : Set Kb) ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((σ' s' : A') : Kb) = a) :
    ∀ s'' : Localization.Away h, ∃ (m : ℕ) (u a a₁ : Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) u ∧ a ∈ R0 ∧ a₁ ∈ R0 ∧
      a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R0 ((Submodule.span R0 (T : Set Kb) ^ m : Submodule R0 Kb) : Set Kb) ∧
      a₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R0 ((Submodule.span R0 (T : Set Kb) ^ m : Submodule R0 Kb) : Set Kb) ∧
      f₀ ^ m * u = a₁ ∧ f₀ ^ m * u * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0 s'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) : Kb) = a := by
  intro x
  obtain ⟨s, k, -, hl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_liftToField_mul_pow_eq A' σ' h hh0 x
  obtain ⟨m, u, a, a₁, hu, ha, ha₁, hai, ha₁i, he1, he2⟩ := hbir s
  obtain ⟨m₂, u₂, b, b₁, hu₂, hb, hb₁, hbi, hb₁i, hf1, hf2⟩ := hbir h
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.le_away A' ((σ' h : A') : Kb)
  have hσU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb)) ((σ' h : A') : Kb) :=
    ⟨hle (σ' h).2, hh0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.inv_mem_away _ _⟩
  refine ⟨m + m₂ * k, u * u₂ ^ k * ((σ' h : A') : Kb) ^ k, a * b₁ ^ k, a₁ * b ^ k,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hle hu) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isUnitIn_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hle hu₂) k)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isUnitIn_pow hσU k),
    mul_mem ha (pow_mem hb₁ k), mul_mem ha₁ (pow_mem hb k), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow hB hai (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.pow_mem_idealIntegralClosure_pow hB hb₁i k),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow hB ha₁i (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.pow_mem_idealIntegralClosure_pow hB hbi k), ?_, ?_⟩
  · subst he1 hf2; ring
  · subst he2 hf1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe, ← hl]; ring

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.FiniteTypeAway
