import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartShrinking
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.CenteredChartShrinking
universe u

theorem existsCentredShrunkChart_of_chartAway (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]
    (hex : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
      (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
      ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K))
        (A R : Subalgebra Λ K) (Sg : Set K),
      ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → Sg.Finite → IsGeneratedOn A π Sg →
      (∀ R' ∈ spec A, (p : K) ∈ π R') → (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') →
      (1 : K) ∉ π R → IsLogRegularWithDivisorsPrincipal π D R →
      (∀ i, (D i).Finite) → (∀ i, ∀ O ∈ D i, IsDVRSubalgebra O) →
      ∀ C : LogCoordinates R (boundaryIdealWithDivisors π D R), ∃ s ∈ A, IsUnitIn R s ∧ ∃ α β : Fin C.r → ℤ,
        Nonempty (ToricAdicChart p (away A s) C.Q C.e α β) ∧ IsBoundaryCompatibleChart π D (away A s) C.e α β ∧ unitMonomial C.e α ∈ nonUnitsIn R)
    (haway : ChartAway.{u}) : ExistsCentredShrunkChart Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ π m D A R Sg hp hA hR hSg hGen hpπ htπ h1 hGood hDfin hDdvr C
  haveI : IsNoetherianRing Λ := hB.noeth
  obtain ⟨s₁, hs₁, hs₁R, α, β, ⟨T⟩, hbd, hnu⟩ :=
    hex p κ red ee m₀ sb t ph hB K π D A R Sg hp hA hR hSg hGen hpπ htπ h1 hGood hDfin hDdvr C
  obtain ⟨hch, hspec⟩ := (chartAxioms_of_isNoetherianRing Λ).away_chart hA hs₁ hs₁R.2.1
  have hR₁ : R ∈ spec (away A s₁) := by rw [hspec]; exact ⟨hR, hs₁R⟩
  obtain ⟨s₂, hs₂, hs₂R, hcs⟩ := exists_isUnitIn_isCentredShrunk_away Λ K (away A s₁) R _ C hch hR₁
  obtain ⟨hch₂, hspec₂⟩ := (chartAxioms_of_isNoetherianRing Λ).away_chart hch hs₂ hs₂R.2.1
  obtain ⟨n, hn, haa⟩ := exists_away_away_eq hs₁ hs₂ hs₁R.2.1 hs₂R.2.1
  refine ⟨s₁ * (s₁ ^ n * s₂), A.mul_mem hs₁ hn, isUnitIn_mul hs₁R (isUnitIn_mul (isUnitIn_pow hs₁R n) hs₂R), α, β, ?_, ?_, hnu, ?_⟩
  · rw [← haa]; exact haway p (away A s₁) C.Q C.e α β T s₂ hs₂ hs₂R.2.1
  · rw [← haa]
    intro R' hR'
    rw [hspec₂] at hR'
    exact hbd R' hR'.1
  · rw [← haa]; exact hcs

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.CenteredChartShrinking
