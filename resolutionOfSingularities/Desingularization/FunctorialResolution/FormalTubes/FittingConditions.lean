import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def minorsIdeal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (j n : ℕ) (m : Fin n → M) : Ideal R :=
  Ideal.span {x | ∃ (r : Fin (n - j) → Fin n → R) (c : Fin (n - j) ↪ Fin n),
    (∀ a, ∑ i, r a i • m i = 0) ∧ x = (Matrix.of fun a b => r a (c b)).det}

def FittingIdealIndependence : Prop :=
  ∀ (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (j n : ℕ) (m : Fin n → M),
    Submodule.span R (Set.range m) = ⊤ → fittingIdeal R M j = minorsIdeal j n m

def FittingIdealBaseChange : Prop :=
  ∀ (R R' M : Type u) [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M] [Module R M] (j : ℕ),
    Module.Finite R M → fittingIdeal R' (TensorProduct R R' M) j = (fittingIdeal R M j).map (algebraMap R R')

def FittingIdealEqJacobian : Prop :=
  ∀ (k B A : Type u) [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] (F : GenericallySmoothFamily k B)
    (E : EtaleCoordinateChart F A) (N : ℕ),
    (letI := polynomialAlgebraOf (k := k) F.parameter
     fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension) ⊔ Ideal.span {F.parameter ^ N} =
      (Ideal.span (E.jacobianDets N)).map E.restriction ⊔ Ideal.span {F.parameter ^ N}

def ExistsAnnihilatorH1Cotangent : Prop :=
  ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B), ∃ h₃ : ℕ, AnnihilatesH1Cotangent F h₃

def ChartsNoetherian : Prop :=
  ∀ (k B : Type u) [Field k] [PerfectField k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A]
    [Algebra k A] (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords),
    IsNoetherianRing (E.ambientChartAt N M₄ M g J) ∧ IsNoetherianRing (E.fittingChartAt g J)

def ParameterCompletionNoetherian : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (t : S), IsNoetherianRing (ParameterCompletion S t)

end Desingularization.FunctorialResolution.FormalTubes
