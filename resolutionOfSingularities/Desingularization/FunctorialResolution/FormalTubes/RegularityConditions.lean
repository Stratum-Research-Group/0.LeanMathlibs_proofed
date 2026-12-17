import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def RegularityTransferModSquare : Prop :=
  ∀ (S S' : Type u) [CommRing S] [CommRing S'] [IsNoetherianRing S] [IsNoetherianRing S'] (f : S →+* S') (t : S),
    t ∈ nonZeroDivisors S → f t ∈ nonZeroDivisors S' →
    (∀ x : S', ∃ s : S, x - f s ∈ Ideal.span {f t ^ 2}) →
    (∀ s : S, f s ∈ Ideal.span {f t ^ 2} → s ∈ Ideal.span {t ^ 2}) →
    ∀ (Q' : Ideal S') [Q'.IsPrime], f t ∈ Q' →
      (IsRegularLocalRing (Localization.AtPrime Q') ↔ IsRegularLocalRing (Localization.AtPrime (Q'.comap f)))

def BlowupRegularityFormalInvariance : Prop :=
  ∀ (S S' : Type u) [CommRing S] [CommRing S'] [IsNoetherianRing S] [IsNoetherianRing S'] (f : S →+* S') (t : S),
    t ∈ nonZeroDivisors S → f t ∈ nonZeroDivisors S' →
    (∀ n : ℕ, (∀ x : S', ∃ s : S, x - f s ∈ Ideal.span {f t ^ n}) ∧
      ∀ s : S, f s ∈ Ideal.span {f t ^ n} → s ∈ Ideal.span {t ^ n}) →
    ∀ (J : Ideal S) (m : ℕ), t ^ m ∈ J → (RegularOverParameter J t ↔ RegularOverParameter (J.map f) (f t))

def BlowupRegularityPolynomialInvariance : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (c : ℕ) (t : S) (J : Ideal S),
    (RegularOverParameter J t ↔ RegularOverParameter (J.map (MvPolynomial.C : S →+* MvPolynomial (Fin c) S)) (MvPolynomial.C t))

def ParameterCompletionModPow : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (t : S) (n : ℕ),
    (∀ x : ParameterCompletion S t, ∃ s : S, x - algebraMap S (ParameterCompletion S t) s ∈ Ideal.span {algebraMap S (ParameterCompletion S t) t ^ n}) ∧
      ∀ s : S, algebraMap S (ParameterCompletion S t) s ∈ Ideal.span {algebraMap S (ParameterCompletion S t) t ^ n} → s ∈ Ideal.span {t ^ n}

end Desingularization.FunctorialResolution.FormalTubes
