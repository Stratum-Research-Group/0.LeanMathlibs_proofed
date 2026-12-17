import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.KernelAndLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimes V Λ kb := by
  intro hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb _hbij _hbijb _hft hR hRF hRb hRbF hred hRC hπ hπb hMP P τP R Rb hPτ hRc
    hRbc S' _ C' L Lb A' σ' z δ f₀ hUP z₂ τ₂ τQ₂ Rb₂ hz₂ hp₂ hπ₂ ht₂ hlt₂ hQ₂ hRb₂
  obtain ⟨hLΦ, -, hRA, hspec, hσ, hker, hιA, -, hz, -, hFFz, -, hNonU, -⟩ := hUP
  have hkz : RingHom.ker σ' ≤ z := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hFFz
  have hRe : R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z.map σ') := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.eq_localizationAt_map hσ hRA hNonU
  have key : ∀ (P₁ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τ₁ τ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R₁ R₂ : Subalgebra Λ K) (Rb₁ Rb₂ : Subalgebra kb Kb),
      D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P₁ R₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P₂ R₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) τ₁ Rb₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (Tb : Set Kb))) τ₂ Rb₂ → (R₁ = R₂ ↔ Rb₁ = Rb₂) := by
    intro P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂ c₁ c₂ u₁ u₂ t₁ t₂
    have h12 := hTC hAC K Kb jj F Fb red D T Tb hR hRF hRb hRbF hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
      c₁ c₂ u₁ u₂ t₁ t₂
    have h21 := hTC hAC K Kb jj F Fb red D T Tb hR hRF hRb hRbF hred hRC hπ hπb hMP P₂ P₁ τ₂ τ₁ R₂ R₁ Rb₂ Rb₁
      c₂ c₁ u₂ u₁ t₂ t₁
    exact ⟨fun h => le_antisymm (h21.1 (le_of_eq h)) (h12.1 (le_of_eq h.symm)),
      fun h => le_antisymm (h21.2 (le_of_eq h)) (h12.2 (le_of_eq h.symm))⟩
  have lz : ∀ {z₁ z₃ : Ideal S'}, z₁.IsPrime → z₃.IsPrime → RingHom.ker σ' ≤ z₁ → RingHom.ker σ' ≤ z₃ →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z₁.map σ') = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z₃.map σ') ↔ z₁ = z₃) := by
    intro z₁ z₃ h₁ h₃ k₁ k₃
    exact ⟨fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_injective_of_ker_le hσ k₁ k₃ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizationAt_injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_isPrime_of_ker_le hσ h₁ k₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_isPrime_of_ker_le hσ h₃ k₃) h),
      fun h => h ▸ rfl⟩
  have hQ₂' : D.IsChartTiltOf V τQ₂ (τ₂.comp L.Φ) := by rw [hLΦ]; exact hQ₂
  have hk₂ : RingHom.ker σ' ≤ z₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.ker_le_of_mem C' hker hp₂ hπ₂
  obtain ⟨P₂, hc₂, w₂, hw₂, hcen₂⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.exists_untiltPoint_center V hAC red D hRC C' L A' σ' hσ hker hιA z₂ τ₂ τQ₂ hz₂ hp₂ hπ₂ ht₂ hlt₂ hQ₂'
  have hU₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z₂.map σ')) :=
    ⟨hspec ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_isPrime_of_ker_le hσ hz₂ hk₂, rfl⟩, w₂, hw₂, hcen₂⟩
  refine ⟨?_, ?_⟩
  · rw [eq_comm, ← key P P₂ τP τQ₂ R _ Rb Rb₂ hPτ hc₂ hRc hU₂ hRbc hRb₂, hRe, lz hz hz₂ hkz hk₂, eq_comm]
  · intro z₃ τ₃ τQ₃ Rb₃ hz₃ hp₃ hπ₃ ht₃ hlt₃ hQ₃ hRb₃ he
    have hQ₃' : D.IsChartTiltOf V τQ₃ (τ₃.comp L.Φ) := by rw [hLΦ]; exact hQ₃
    have hk₃ : RingHom.ker σ' ≤ z₃ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.ker_le_of_mem C' hker hp₃ hπ₃
    obtain ⟨P₃, hc₃, w₃, hw₃, hcen₃⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.exists_untiltPoint_center V hAC red D hRC C' L A' σ' hσ hker hιA z₃ τ₃ τQ₃ hz₃ hp₃ hπ₃ ht₃ hlt₃ hQ₃'
    have hU₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (T : Set K))) P₃ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' (z₃.map σ')) :=
      ⟨hspec ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.map_isPrime_of_ker_le hσ hz₃ hk₃, rfl⟩, w₃, hw₃, hcen₃⟩
    exact (lz hz₃ hz₂ hk₃ hk₂).1
      ((key P₃ P₂ τQ₃ τQ₂ _ _ Rb₃ Rb₂ hc₃ hc₂ hU₃ hU₂ hRb₃ hRb₂).2 he)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart_conditional (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm V Λ kb :=
  fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerTransferToUntilt_of_tubesChart V Λ kb hTC

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterTransferToUntiltOfTubes
