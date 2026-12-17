import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.DescendedIdeals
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

def DescentPackage (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 : Ideal (S.DilatationPolynomialRing h))
    (b : S.DilatationPolynomialRing h) (B : Type u) [CommRing B] [Algebra (S.normalizedChart h 𝔞 b) B] [Algebra k B]
    [IsScalarTower k (S.normalizedChart h 𝔞 b) B] (n : ℕ) (J1 N1 : Ideal B) : Prop :=
  Module.FaithfullyFlat (S.normalizedChart h 𝔞 b) B ∧ Algebra.Smooth (S.normalizedChart h 𝔞 b) B ∧ Algebra.FiniteType k B ∧
  (∀ (p : Ideal B) [p.IsPrime], IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) ∧
  algebraMap (S.normalizedChart h 𝔞 b) B (S.normalizedChartParameter h 𝔞 b) ^ n ∈ J1 ∧ algebraMap (S.normalizedChart h 𝔞 b) B (S.normalizedChartParameter h 𝔞 b) ^ n ∈ N1 ∧
  Desingularization.FunctorialResolution.Ingredients.integralClosureSet J1 = (J1 : Set B) ∧ Desingularization.FunctorialResolution.Ingredients.integralClosureSet N1 = (N1 : Set B) ∧
  (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ z₁ z₂ : HahnArc k κ B (algebraMap (S.normalizedChart h 𝔞 b) B (S.normalizedChartParameter h 𝔞 b)),
      (∀ a : S.normalizedChart h 𝔞 b, z₁.toAlgHom (algebraMap (S.normalizedChart h 𝔞 b) B a) = z₂.toAlgHom (algebraMap (S.normalizedChart h 𝔞 b) B a)) →
        supNorm z₁ (J1 : Set B) = supNorm z₂ (J1 : Set B)) ∧
  (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ z₁ z₂ : HahnArc k κ B (algebraMap (S.normalizedChart h 𝔞 b) B (S.normalizedChartParameter h 𝔞 b)),
      (∀ a : S.normalizedChart h 𝔞 b, z₁.toAlgHom (algebraMap (S.normalizedChart h 𝔞 b) B a) = z₂.toAlgHom (algebraMap (S.normalizedChart h 𝔞 b) B a)) →
        supNorm z₁ (N1 : Set B) = supNorm z₂ (N1 : Set B)) ∧
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
      (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
      (∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) →
      ∃ z : HahnArc k κ B (algebraMap (S.normalizedChart h 𝔞 b) B (S.normalizedChartParameter h 𝔞 b)),
        (∀ a, z.toAlgHom (algebraMap (S.normalizedChart h 𝔞 b) B a) = y.toAlgHom a) ∧
        ∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
          (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
          S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
          ∀ (Dim : ℕ) {n₁ n₁' : ℕ} {a₁ a₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
            (hP : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))),
            hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P h₁ h₂ hP Dim →
            (Dim = 0 ∨ fittingValueAtArc k P h₁ h₂ hP (Dim - 1) = 0) →
            supNorm z (J1 : Set B) = fittingValueAtArc k P h₁ h₂ hP Dim ∧
            supNorm z (N1 : Set B) = fittingValueAtArc k P h₁ h₂ hP Dim * max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M)

theorem normalizationParameter_mem_nonZeroDivisors (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    S.normalizedChartParameter h 𝔞 b ∈ nonZeroDivisors (S.normalizedChart h 𝔞 b) := by
  have hu : IsUnit ((S.normalizedChartParameter h 𝔞 b : S.normalizedChart h 𝔞 b) : S.ParameterAwayLocalization h b) := by
    have h1 : IsUnit (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (b * S.chartParameter h)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · apply Subtype.ext
    have hy' := congrArg Subtype.val hy
    exact (hu.mul_right_eq_zero).1 hy'
  · apply Subtype.ext
    have hy' := congrArg Subtype.val hy
    exact (hu.mul_left_eq_zero).1 hy'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
