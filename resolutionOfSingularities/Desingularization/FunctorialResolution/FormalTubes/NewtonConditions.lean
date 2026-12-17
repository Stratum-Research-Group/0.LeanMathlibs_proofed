import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def NewtonLemmaForFamilies : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B) (h₃ : ℕ),
    AnnihilatesH1Cotangent F h₃ → ∀ (E : EtaleCoordinateChart F A) (R : Type u) [CommRing R] [Algebra k R] (y : A →ₐ[k] R)
    (N M₄ μ h₁ : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (δ' : R) (e₀ : Fin E.codim → R),
    IsAdicCompleteNonZeroDivisor R (y E.parameter) → (∀ i, g i ∈ E.vanishingIdeal N) → y (E.jacobianDet g J) * δ' = y E.parameter ^ h₁ →
    h₁ < μ → h₁ + h₃ < M₄ → h₁ + h₃ < μ → 2 * μ + h₁ ≤ N → M₄ ≤ N →
    (∀ i, y (E.newtonVector g J i) = y (E.jacobianDet g J) * y E.parameter ^ μ * e₀ i) →
    (∀ a ∈ E.vanishingIdeal M₄, y a ∈ Ideal.span {y E.parameter ^ M₄}) →
    ∃! ζ : Fin E.codim → R, (∀ i, ζ i + e₀ i ∈ Ideal.span {y E.parameter ^ (μ - h₁)}) ∧
      ∃ ψ : B →ₐ[k] R, (ψ.comp E.restriction) E.parameter = y E.parameter ∧
        (∀ j, (ψ.comp E.restriction) (E.coord (J j)) = y (E.coord (J j)) + y E.parameter ^ μ * ζ j) ∧
        (∀ i, i ∉ Set.range J → (ψ.comp E.restriction) (E.coord i) = y (E.coord i)) ∧
        ∀ a, (ψ.comp E.restriction) a - y a ∈ Ideal.span {y E.parameter}

def UniqueNearestFamilyArc : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B) (h₃ : ℕ),
    AnnihilatesH1Cotangent F h₃ → ∀ (E : EtaleCoordinateChart F A) (κ : Type u) [Field κ] [Algebra k κ] (y : HahnArc k κ A E.parameter) (n N : ℕ),
    IsAlgClosed κ → 2 * F.fittingExponent + h₃ < n → n ≤ N → 2 * n ≤ N →
    supNorm y (E.vanishingIdeal N) ≤ hahnNorm (y.toAlgHom E.parameter) ^ n →
    (∃ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) ∧
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤ hahnNorm (y.toAlgHom (E.jacobianDet g J))) ∧
    ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) →
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤ hahnNorm (y.toAlgHom (E.jacobianDet g J)) →
      ∃! P : HahnArc k κ B F.parameter, P.toAlgHom F.parameter = y.toAlgHom E.parameter ∧
        (∀ i, i ∉ Set.range J → P.toAlgHom (E.restriction (E.coord i)) = y.toAlgHom (E.coord i)) ∧
        arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter) ^ (n - F.fittingExponent)

end Desingularization.FunctorialResolution.FormalTubes
