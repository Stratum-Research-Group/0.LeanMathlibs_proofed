import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialMap
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent

open Desingularization.FunctorialResolution.FormalTubes

def NormalizedRegularOfRegular : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] (t : A) (J₂ JA : Ideal A),
    t ≠ 0 → (J₂ : Set A) ⊆ integralClosureOfIdeal JA → (JA : Set A) ⊆ integralClosureOfIdeal J₂ → RegularOverParameter J₂ t → NormalizedBlowupRegularOver JA t

noncomputable abbrev baseInclusion (k A₁ : Type u) [Field k] [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
    (s : MvPolynomial σZ k) : A₁ →+* AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s :=
  (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)).comp
    (MvPolynomial.C.comp MvPolynomial.C)

def NormalizedRegularityDescends : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A₁ : Type u) [CommRing A₁] [IsDomain A₁] [IsNoetherianRing A₁]
    [Algebra k A₁] [Algebra.FiniteType k A₁] (c : ℕ) (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k),
    (∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) → ∀ (TA : A₁) (JFF : Ideal A₁),
    NormalizedBlowupRegularOver (JFF.map (baseInclusion k A₁ c σZ s)) (baseInclusion k A₁ c σZ s TA) → NormalizedBlowupRegularOver JFF TA

end Desingularization.FunctorialResolution.AdicRegularityDescent
