import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.JetGroupoidData
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial

def QuotientSmoothOfSmoothMap : Prop :=
  ∀ (k : Type u) [Field k] (A C : Type u) [CommRing A] [CommRing C] [Algebra k A] [Algebra k C] [Algebra A C]
    [IsScalarTower k A C], (algebraMap A C).Smooth → ∀ IS : Ideal A, Algebra.Smooth k (A ⧸ IS) →
    Algebra.Smooth k (C ⧸ IS.map (algebraMap A C))

def NormalizedBlowupSmoothOffBaseChange : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A C : Type u) [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra A C] [IsScalarTower k A C] [Algebra.FiniteType k A] [IsReduced A] [Algebra.FiniteType k C] [IsReduced C],
    (algebraMap A C).Smooth → ∀ 𝔞 IS : Ideal A, NormalizedBlowupSmoothAway k (K := FractionRing A) 𝔞 IS →
    NormalizedBlowupSmoothAway k (K := FractionRing C) (𝔞.map (algebraMap A C)) (IS.map (algebraMap A C))

def SmoothNeighborhoodOfPrime : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (IS : Ideal A), IS.IsPrime →
    ∃ (g : A) (_ : g ∉ IS) (d : ℕ) (t : Fin d → A),
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [IsLocalization.Away g B],
        Algebra.Smooth k (B ⧸ IS.map (algebraMap A B)) ∧
        (MvPolynomial.aeval (fun i => Ideal.Quotient.mk (IS.map (algebraMap A B)) (algebraMap A B (t i))) :
          MvPolynomial (Fin d) k →ₐ[k] B ⧸ IS.map (algebraMap A B)).toRingHom.Etale

def FrobeniusImageSmooth : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Type u) [CommRing A]
    [Algebra k A] (IS : Ideal A), IS.IsPrime → Algebra.Smooth k (A ⧸ IS) → ∀ e : ℕ,
    Algebra.FiniteType k (powerSubalgebra k IS (p ^ e)) ∧ Algebra.Smooth k (powerSubalgebra k IS (p ^ e))

def FrobeniusImageLocalizes : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (B B' : Type u) [CommRing B]
    [CommRing B'] [Algebra k B] [Algebra k B'] [Algebra B B'] [IsScalarTower k B B'] (IS : Ideal B), IS.IsPrime →
    ∀ (e : ℕ) (σ : powerSubalgebra k IS (p ^ e) →ₐ[k] B), (∀ c, Ideal.Quotient.mk IS (σ c) = (c : B ⧸ IS)) →
    ∀ f : powerSubalgebra k IS (p ^ e), σ f ∉ IS → IsLocalization.Away (σ f) B' →
    ∀ IS' : Ideal B', IS' = IS.map (algebraMap B B') → ∀ ι : powerSubalgebra k IS (p ^ e) →ₐ[k] powerSubalgebra k IS' (p ^ e),
      (∀ x : B, (ι ⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ : B' ⧸ IS') = Ideal.Quotient.mk _ (algebraMap B B' x ^ (p ^ e))) →
      @IsLocalization.Away _ _ f _ _ ι.toRingHom.toAlgebra

def ChartConstantBounds (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) (h h₃ : ℕ) : Prop :=
  ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    (∀ D : ℕ, (letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
        ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) →
      (letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
       Q.chartParameter h₁ h₂ ^ h ∈ fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D)) ∧
    ∀ F : GenericallySmoothFamily k (Q.Chart h₁ h₂), F.parameter = Q.chartParameter h₁ h₂ → AnnihilatesH1Cotangent F h₃

def BasisChartConditions : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A C : Type u) [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra A C] [IsScalarTower k A C] [Algebra.FiniteType k A] [IsReduced A] [Algebra.FiniteType k C] [IsReduced C]
    (M : Submonoid A) [IsLocalization M C] (𝔠 IS : Ideal A) (Q : BigradedData A (FractionRing A)), IsReesData Q 𝔠 IS →
    Q.bigradedAlgebra.FG → ∀ h h₃ : ℕ, ChartConstantBounds k Q h h₃ →
    ∀ (s : Finset ℕ) (e : ℕ → FractionRing A), (∀ D ∈ s, e D ∈ Q.piece 0 ∧ IsIdempotentElem (e D)) →
      (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → e D * e D' = 0) → ∑ D ∈ s, e D = 1 →
      (∀ D ∈ s, ∀ Qe : BigradedData A (Localization.Away (e D)), IsRestriction Q (e D) Qe → HasRelativeDimension k Qe D) →
    ∀ (φ : FractionRing A →+* FractionRing C),
      φ.comp (algebraMap A (FractionRing A)) = (algebraMap C (FractionRing C)).comp (algebraMap A C) →
    ∀ QC : BigradedData C (FractionRing C), IsReesData QC (𝔠.map (algebraMap A C)) (IS.map (algebraMap A C)) →
    ∀ (a b : ℕ), a ∈ s → b ∈ s → ∀ (n n' : ℕ) (m₁ m₂ : FractionRing C) (h₁ : m₁ ∈ QC.piece (n + 1, 0))
      (h₂ : m₂ ∈ QC.piece (0, n' + 1)), m₁ * φ (e a) = m₁ → m₂ * φ (e b) = m₂ →
      letI : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (QC.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (QC.chartParameter h₁ h₂)) ∧
      (∀ P : PrimeSpectrum (Localization.Away (QC.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (QC.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (QC.chartParameter h₁ h₂)))) =
            if a = b then a else 0) ∧
      QC.chartParameter h₁ h₂ ^ h ∈ fittingIdeal (QC.Chart h₁ h₂) (KaehlerDifferential k[X] (QC.Chart h₁ h₂))
        (if a = b then a else 0) ∧
      ∀ F : GenericallySmoothFamily k (QC.Chart h₁ h₂), F.parameter = QC.chartParameter h₁ h₂ → AnnihilatesH1Cotangent F h₃

end Desingularization.FunctorialResolution.SetupOverBase
