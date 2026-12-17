import Desingularization.FunctorialResolution.JetTubes.JetSetup.DescentPackages
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem exists_chart_ideals (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 : Ideal (S.DilatationPolynomialRing h))
    (b : S.DilatationPolynomialRing h) {B : Type u} [iB : CommRing B] [iA : Algebra (S.normalizedChart h 𝔞 b) B] [iK : Algebra k B]
    [iT : IsScalarTower k (S.normalizedChart h 𝔞 b) B] {n : ℕ} {J1 N1 : Ideal B} (hP : S.DescentPackage h φ 𝔞 b B n J1 N1) :
    ∃ J0 N0 : Ideal (S.normalizedChart h 𝔞 b), S.normalizedChartParameter h 𝔞 b ^ n ∈ J0 ∧ S.normalizedChartParameter h 𝔞 b ^ n ∈ N0 ∧
      Desingularization.FunctorialResolution.Ingredients.integralClosureSet J0 = (J0 : Set (S.normalizedChart h 𝔞 b)) ∧ Desingularization.FunctorialResolution.Ingredients.integralClosureSet N0 = (N0 : Set (S.normalizedChart h 𝔞 b)) ∧
      ∀ (κ : Type u) [Field κ] [Algebra k κ] (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b))
        (z : HahnArc k κ B (algebraMap (S.normalizedChart h 𝔞 b) B (S.normalizedChartParameter h 𝔞 b))),
        (∀ a : S.normalizedChart h 𝔞 b, z.toAlgHom (algebraMap (S.normalizedChart h 𝔞 b) B a) = y.toAlgHom a) →
        supNorm y (J0 : Set (S.normalizedChart h 𝔞 b)) = supNorm z (J1 : Set B) ∧
          supNorm y (N0 : Set (S.normalizedChart h 𝔞 b)) = supNorm z (N1 : Set B) := by
  obtain ⟨hff, hsm, hft, hloc, hTJ, hTN, hiJ, hiN, hinvJ, hinvN, -⟩ := hP
  have r1 := @SmoothCoverDescent.exists_descended_ideal_pointNorm k (S.normalizedChart h 𝔞 b) B _ _ iB _ iA iK iT hff hsm hft hloc
    (S.normalizedChartParameter h 𝔞 b) (S.normalizationParameter_mem_nonZeroDivisors h 𝔞 b) J1 n hTJ hiJ hinvJ
  have r2 := @SmoothCoverDescent.exists_descended_ideal_pointNorm k (S.normalizedChart h 𝔞 b) B _ _ iB _ iA iK iT hff hsm hft hloc
    (S.normalizedChartParameter h 𝔞 b) (S.normalizationParameter_mem_nonZeroDivisors h 𝔞 b) N1 n hTN hiN hinvN
  obtain ⟨J0, hTJ0, hiJ0, hJ0⟩ := r1
  obtain ⟨N0, hTN0, hiN0, hN0⟩ := r2
  exact ⟨J0, N0, hTJ0, hTN0, hiJ0, hiN0, fun κ _ _ y z hz => ⟨hJ0 κ y z hz, hN0 κ y z hz⟩⟩

set_option maxHeartbeats 8000000 in
theorem jet_property_of_descent_packages
    (hpkg : ∀ h ∈ S.quotientIdealA, ∀ φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
      (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p)) →
      (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) →
      ∀ 𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h), S.chartParameter h ^ S.innerBound ∈ 𝔞 →
        (∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
          (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
          (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
            (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
              Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤))) →
        ∀ b ∈ 𝔟, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (S.normalizedChart h 𝔞 b) B) (_ : Algebra k B)
          (_ : IsScalarTower k (S.normalizedChart h 𝔞 b) B) (n : ℕ) (J1 N1 : Ideal B), S.DescentPackage h φ 𝔞 b B n J1 N1) :
    S.NormalizedIdealsExist := by
  intro h hh φ h1 h2 𝔞 𝔟 hT h3 b hb
  have hp := hpkg h hh φ h1 h2 𝔞 𝔟 hT h3 b hb
  obtain ⟨B, i1, i2, i3, i4, n, J1, N1, hP⟩ := hp
  have hc := S.exists_chart_ideals h φ 𝔞 b hP
  obtain ⟨J0, N0, hTJ0, hTN0, hiJ0, hiN0, hnrm⟩ := hc
  have hval := hP.2.2.2.2.2.2.2.2.2.2
  refine ⟨n, J0, N0, hTJ0, hTN0, hiJ0, hiN0, ?_⟩
  intro κ _ _ hκ y ξ hu hc P hPT hPk hd Dim n₁ n₁' a₁ a₂ h₁ h₂ hPu hfit hDim
  have hz := hval κ hκ y ξ hu hc
  obtain ⟨z, hz, hform⟩ := hz
  have hf := hform P hPT hPk hd Dim h₁ h₂ hPu hfit hDim
  have e := hnrm κ y z hz
  exact ⟨e.1.trans hf.1, e.2.trans hf.2⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
