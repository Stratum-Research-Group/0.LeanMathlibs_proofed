import Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def RationalChartSettingDense (n ρ : ℕ) (D : UniformizationData k Ω E) (C : RationalChart D) : Prop :=
  D.IsValidWithoutGoodOrDensity n ρ ∧ IsCompletedAlgClosureSetup D.residueField ∧ D.StandingConventions ∧ C.IsOfRationalType

def GaloisTowerAndAction (D : UniformizationData k Ω E) (C : RationalChart D) : Prop :=
  (FiniteDimensional D.K C.chartGaloisExtension ∧ IsGalois D.K C.chartGaloisExtension) ∧
  (∀ z ∈ C.chartGaloisExtension, ∃ a ∈ C.R, ∃ b ∈ C.R, b ≠ 0 ∧ z = a / b) ∧
  ∀ τ : E ≃ₐ[D.K] E, (∀ j, τ (C.transcendenceBasis j) = C.transcendenceBasis j) ∧
    (∀ i, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ τ (C.xPrimeE i) = ζ * C.xPrimeE i) ∧
    (∀ i, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ τ (C.sigmaE i) = ζ * C.sigmaE i) ∧
    ∀ p, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ (C.center p = 0 → τ (C.uE p) = ζ * C.uE p) ∧
      (C.center p ≠ 0 → τ (C.uE p) = ζ⁻¹ * (C.uE p + (C.center p - τ (C.center p)) / C.laurentMonomial (C.radiusExponent p)))

def IntegralPartEtaleRegular (D : UniformizationData k Ω E) (C : RationalChart D) : Prop :=
  C.S = RationalChart.localizationAway ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra)
    C.maximalIdealSet ∧
  (∃ h : C.polynomialLocalRing ≤ C.S, @Algebra.EssentiallyEtale C.polynomialLocalRing C.S _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
  (∃ _ : IsRegularLocalRing C.S, ∃ y : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → C.S,
    (∀ v, (y v : E) = ((C.vars v : C.R) : E)) ∧ Ideal.span (Set.range y) = maximalIdeal C.S) ∧
  (∃ h : C.S ≤ C.R, @Algebra.LocalIndEtale C.S C.R _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
  ∀ z ∈ C.maximalIdealSet, ∃ (t : ℕ) (f : Fin t → E) (g : Fin t → E), (∀ i, f i ∈ C.S ∧ f i ∈ C.maximalIdealSet) ∧ (∀ i, g i ∈ C.R) ∧
    z = ∑ i, f i * g i

def InertiaFixingBoundaryTrivial (D : UniformizationData k Ω E) (C : RationalChart D) : Prop :=
  ∀ τ : E ≃ₐ[D.K] E, (∀ z ∈ C.S, τ z ∈ C.S) →
    (∀ z ∈ C.S, τ z - z ∈ C.maximalIdealSet) → (∀ i, τ (C.xPrimeE i) = C.xPrimeE i) →
    (∀ i, τ (C.sigmaE i) = C.sigmaE i) → ∀ z ∈ C.chartGaloisExtension, τ z = z

def RegularLocalizationOfNormalization (D : UniformizationData k Ω E) (C : RationalChart D) (O₁ : Subalgebra k E) : Prop :=
  (∃ M : Ideal (kummerNormalization D.K O₁ C.kummerRoots C.chartRootOrder), M.IsMaximal ∧ C.Sn = localizationAt (kummerNormalization D.K O₁ C.kummerRoots C.chartRootOrder) M) ∧
  (∃ h : C.Sn ≤ C.S, @Algebra.EssentiallyEtale C.Sn C.S _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
  (∃ _ : IsRegularLocalRing C.Sn, ∃ nb : Fin (C.r + D.numBoundary) → C.Sn, (∀ i, (nb i : E) = C.kummerRoots i) ∧
    CodimOne.Local.Statement.IsPartOfRegularSystem nb) ∧
  (∃ h : C.Sn ≤ C.R, @Algebra.LocalIndEtale C.Sn C.R _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
  IsWeakKummerData D.K O₁ C.kummerRadicands C.kummerRoots C.chartRootOrder

end

def GaloisTowerAndActionHoldsDense : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSettingDense n ρ D C → GaloisTowerAndAction D C

def IntegralPartEtaleRegularHoldsDense : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSettingDense n ρ D C → IntegralPartEtaleRegular D C

def InertiaFixingBoundaryTrivialHoldsDense : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSettingDense n ρ D C → InertiaFixingBoundaryTrivial D C

def RegularLocalizationOfNormalizationHoldsDense : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSettingDense n ρ D C →
  ∀ O₁ : Subalgebra k E, (O₁ : Set E) = (C.S : Set E) ∩ D.K →
    C.S = RationalChart.localizationAway ((integralClosure O₁ E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra) C.maximalIdealSet →
    RegularLocalizationOfNormalization D C O₁

end Foliation.AllRanks.Local.TowerCharts
