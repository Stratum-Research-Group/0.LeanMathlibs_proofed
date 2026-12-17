import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev chartAlgebra {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Algebra k (Q.Chart h₁ h₂) :=
  ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra

abbrev TubeRing (i j : Fin S.jetData.rank) : Type u :=
  Localization.Away (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)

abbrev tubeRingAlgebra (i j : Fin S.jetData.rank) : Algebra k (S.TubeRing i j) :=
  ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp
    ((MvPolynomial.C : powerSubalgebra k Q.baseIdeal q →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank).comp (algebraMap k (powerSubalgebra k Q.baseIdeal q)))).toAlgebra

attribute [local instance] chartAlgebra tubeRingAlgebra

structure TubeChart (i j : Fin S.jetData.rank) {a' b' : ℕ} (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)) where
  fiberData : @GenericallySmoothFamily k _ (Q.Chart h₁ h₂) _ (chartAlgebra h₁ h₂)
  embeddingData : @EtaleCoordinateChart k _ (Q.Chart h₁ h₂) _ (chartAlgebra h₁ h₂) fiberData (S.TubeRing i j) _ (S.tubeRingAlgebra i j)
  fiberData_parameter : fiberData.parameter = Q.chartParameter h₁ h₂
  fiberData_height : fiberData.fittingExponent = S.fittingExponent
  bound_constant : @AnnihilatesH1Cotangent k (Q.Chart h₁ h₂) _ _ (chartAlgebra h₁ h₂) fiberData S.h₃
  embeddingData_parameter : embeddingData.parameter = algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)
  embeddingData_map : ∀ x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank,
    embeddingData.restriction (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) x) = chartPolynomialEval Q S.jetLift.toRingHom S.jetElements S.jetData.degree S.isJetOf.1 h₁ h₂ x
  embeddingData_rank : embeddingData.numCoords = S.jetData.rank + S.dim
  embeddingData_coordinates : ∀ l : Fin (S.jetData.rank + S.dim), embeddingData.coord (embeddingData_rank ▸ l) =
    algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)
      (Fin.append (fun l' : Fin S.jetData.rank => (MvPolynomial.X (some l') : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))
        (fun i' : Fin S.dim => MvPolynomial.C (S.etaleCoordinates i')) l)

structure TubeCover where
  chart : ∀ (i j : Fin S.jetData.rank) (a' b' : ℕ), S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) →
    ∀ (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)), S.TubeChart i j h₁ h₂
  cover : ∀ (Λ : Type u) [Field Λ] (P : Q.FibrePoint Λ), P.HasParameter 0 →
    ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (_ : S.jetData.degree i = (a' + 1, 0)) (_ : S.jetData.degree j = (0, b' + 1)),
      P.eval (Q.generator (S.isJetOf.1 i)) ≠ 0 ∧ P.eval (Q.generator (S.isJetOf.1 j)) ≠ 0

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
