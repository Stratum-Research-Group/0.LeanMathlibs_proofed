import Desingularization.FunctorialResolution.JetTubes.JetSetup.DescentIdealProperty
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.CoverAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalityOfNormalizedCharts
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

def ExistsDescentPackage : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k)
      (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 : Ideal (S.DilatationPolynomialRing h))
      (b : S.DilatationPolynomialRing h) [Algebra (S.DilatationPolynomialRing h) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))]
      [Algebra.Smooth (S.DilatationPolynomialRing h) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))]
      (_hsurj : Function.Surjective (PrimeSpectrum.comap
        (algebraMap (S.DilatationPolynomialRing h) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))))
      {ι : Type} [Finite ι]
      (u : ι → SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
      (_hcov : ∀ qq : Ideal (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
        qq.IsPrime → algebraMap (S.normalizedChart h 𝔞 b)
          (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b)
            (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
          (S.normalizedChartParameter h 𝔞 b) ∈ qq → ∃ α, u α ∉ qq)
      (n : ℕ) (J1 N1 : Ideal (SmoothCoverDescent.CoverProduct (S.normalizedChartParameter h 𝔞 b) u))
      (_hJ : S.DescentIdeals h φ 𝔞 b (SmoothCoverDescent.CoverProduct (S.normalizedChartParameter h 𝔞 b) u) n J1 N1),
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (S.normalizedChart h 𝔞 b) B) (_ : Algebra k B)
        (_ : IsScalarTower k (S.normalizedChart h 𝔞 b) B) (n : ℕ) (J1 N1 : Ideal B), S.DescentPackage h φ 𝔞 b B n J1 N1

private theorem exists_descent_package_of_cover (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 : Ideal (S.DilatationPolynomialRing h))
    (b : S.DilatationPolynomialRing h) [Algebra (S.DilatationPolynomialRing h) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))]
    [Algebra.Smooth (S.DilatationPolynomialRing h) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))]
    (hsurj : Function.Surjective (PrimeSpectrum.comap
      (algebraMap (S.DilatationPolynomialRing h) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))))
    {ι : Type} [Finite ι]
    (u : ι → SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hcov : ∀ qq : Ideal (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
      qq.IsPrime → algebraMap (S.normalizedChart h 𝔞 b)
          (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b)
            (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
          (S.normalizedChartParameter h 𝔞 b) ∈ qq → ∃ α, u α ∉ qq)
    (n : ℕ) (J1 N1 : Ideal (SmoothCoverDescent.CoverProduct (S.normalizedChartParameter h 𝔞 b) u))
    (hJ : S.DescentIdeals h φ 𝔞 b (SmoothCoverDescent.CoverProduct (S.normalizedChartParameter h 𝔞 b) u) n J1 N1) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (S.normalizedChart h 𝔞 b) B) (_ : Algebra k B)
      (_ : IsScalarTower k (S.normalizedChart h 𝔞 b) B) (n : ℕ) (J1 N1 : Ideal B), S.DescentPackage h φ 𝔞 b B n J1 N1 := by
  refine ⟨SmoothCoverDescent.CoverProduct (S.normalizedChartParameter h 𝔞 b) u, inferInstance, inferInstance, inferInstance, inferInstance, n, J1, N1, ?_⟩
  have hP := SmoothCoverDescent.cover_properties k (S.normalizedChartParameter h 𝔞 b) u hsurj hcov (S.normalization_finiteType h 𝔞 b) (fun p _ => S.normalization_localization_normal h 𝔞 b p)
  exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, hJ⟩

theorem exists_descent_package : S.ExistsDescentPackage := fun h φ 𝔞 b _ _ hsurj _ _ u hcov n J1 N1 hJ =>
  exists_descent_package_of_cover S h φ 𝔞 b hsurj u hcov n J1 N1 hJ

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
