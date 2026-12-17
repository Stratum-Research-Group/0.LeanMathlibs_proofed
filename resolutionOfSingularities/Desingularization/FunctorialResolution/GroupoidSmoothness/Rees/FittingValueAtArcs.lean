import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable def chartFittingIdeal (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (D : ℕ) : Ideal (Q.Chart h₁ h₂) :=
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k[X] (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D

noncomputable def _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.FibrePoint.toChart {Q : BigradedData A K} {Λ : Type u} [CommRing Λ] (P : Q.FibrePoint Λ)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) : Q.Chart h₁ h₂ →+* Λ :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu

noncomputable def fittingValueAtArc (k : Type u) [Field k] [Algebra k A] {Q : BigradedData A K} {κ : Type u} [Field κ]
    (P : Q.FibrePoint (HahnRing κ)) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (D : ℕ) : ℝ :=
  sSup ((fun f => hahnNorm (P.toChart h₁ h₂ hu f)) '' (chartFittingIdeal k Q h₁ h₂ D : Set (Q.Chart h₁ h₂)))

def FittingValueInvariantUnderJetBasisChange : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (κ : Type u) [Field κ]
    [Algebra k κ] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A]
    (Q : BigradedData A K) (e m : ℕ) (κ' : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K)
    (hJ : Q.IsJetBasis (p ^ e) m κ' J w), Q.IsPresentedInDegree J.degreeBound → Q.bigradedAlgebra.FG → Q.baseIdeal.IsRadical → m ≤ p ^ e → 1 ≤ e →
    Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) →
    (∀ x : A, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) →
    ∀ (D : ℕ) (P P' : Q.FibrePoint (HahnRing κ)) (t₀ : HahnRing κ),
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      (∀ c : k, P'.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      P.HasParameter t₀ → P'.HasParameter t₀ → 0 < hahnNorm t₀ → hahnNorm t₀ < 1 →
      (∀ a ∈ Q.baseIdeal, t₀ ∣ P.eval (algebraMap A Q.bigradedAlgebra a)) → (∀ a ∈ Q.baseIdeal, t₀ ∣ P'.eval (algebraMap A Q.bigradedAlgebra a)) →
      ∀ m' ≤ m, ∀ ε : J.BasisChange (HahnRing κ ⧸ Ideal.span {t₀ ^ m'}),
        (∀ c, ε.source c = Ideal.Quotient.mk _ (P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))))) →
        (∀ c, ε.target c = Ideal.Quotient.mk _ (P'.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ' c))))) →
        (∀ l, Ideal.Quotient.mk _ (P.eval (Q.generator (hJ.1 l))) =
          ∑ s, ε.matrix s l * Ideal.Quotient.mk _ (P'.eval (Q.generator (hJ.1 s)))) →
        ∀ {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
          (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
          (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (hu' : IsUnit (P'.eval (Q.generator h₁' * Q.generator h₂'))),
          max (fittingValueAtArc k P' h₁' h₂' hu' D) (hahnNorm t₀ ^ m') = max (fittingValueAtArc k P h₁ h₂ hu D) (hahnNorm t₀ ^ m')

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
