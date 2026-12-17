import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.HomogeneousExpansion
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

section
variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

noncomputable abbrev torsorCoordVar (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (v : Fin n ⊕ Fin r') : TorsorCoordRing p C r' :=
  algebraMap _ _ (MvPolynomial.X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))

def IsStandardProjection (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (pr : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r') : Prop :=
  (∀ s, pr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ofChartRing (p := p) (r' := r') C s) = ofChartRing p C C.xs r' s) ∧
  (∀ i (hi : i ∈ C.xs), pr (torsorCoordVar p C r' (Sum.inl i)) = torsorVar p C C.xs r' (Sum.inl ⟨i, hi⟩)) ∧
  (∀ e, pr (torsorCoordVar p C r' (Sum.inr e)) = torsorVar p C C.xs r' (Sum.inr e)) ∧
  ∀ i ∉ C.xs, pr (torsorCoordVar p C r' (Sum.inl i)) = 0

def IsDescent {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {r' nB : ℕ} (pr : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r') (τL : LocalTranslation p C r' nB)
    (τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB) : Prop :=
  τE.h = MvPolynomial.map pr τL.h ∧
  ∃ prh : Localization.Away τL.h →+* Localization.Away τE.h,
    prh.comp (algebraMap (MvPolynomial (Fin nB) (TorsorCoordRing p C r')) (Localization.Away τL.h)) =
      (algebraMap (MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r')) (Localization.Away τE.h)).comp (MvPolynomial.map pr) ∧
    ∀ e, τE.tau (pr e) = prh (τL.tau e)
end

def ExistsUniqueStandardProjection (p : ℕ) [Fact p.Prime] : Prop := ∀ (n : ℕ) (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ),
  ∃ pr : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r', IsStandardProjection p C r' pr ∧ Function.Surjective pr ∧
    RingHom.ker pr = Ideal.span {x | ∃ i ∉ C.xs, x = torsorCoordVar p C r' (Sum.inl i)} ∧
    ∀ pr', IsStandardProjection p C r' pr' → pr' = pr

def ZeroSectionNbhdMapDescends (p : ℕ) [Fact p.Prime] : Prop := ∀ (n : ℕ) (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' nB : ℕ)
  (τL : LocalTranslation p C r' nB) (pr : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r'), IsStandardProjection p C r' pr → FixesUnusedVars τL →
  ∃ τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB, IsDescent p pr τL τE

def DescendedMapInheritsProperties (p : ℕ) [Fact p.Prime] : Prop := ∀ (n nB : ℕ) (S SB : Type u) [CommRing S] [CommRing SB] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
  (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (l r r' : ℕ) (B : BaseLogLift p CB l C) (τL : LocalTranslation p C r' nB) (pr : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r')
  (τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB) (lab : Fin r ≃ ↥C.xs ⊕ Fin r'),
  IsStandardProjection p C r' pr → IsDescent p pr τL τE → IdentityOnZeroSection τL → AdditivityRing τL → FixesTorsorCoords B τL →
  IsIdentityOnZeroSection τE ∧ IsAdditiveInFiberCoords τE ∧ (∀ a, τE.tau (torsorCoord p C C.xs lab a) = τE.baseMap (torsorCoord p C C.xs lab a)) ∧
    ∀ sB : SB, τE.tau (ofChartRing p C C.xs r' (B.L.Φ sB)) = τE.baseMap (ofChartRing p C C.xs r' (B.L.Φ sB))

section
variable (p : ℕ) [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S]

noncomputable def weightSubgroup {j : ℕ} {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Jx : Finset (Fin n)) (r' : ℕ)
    (𝒜 : (Fin j → ℤ) → AddSubgroup S) (wS : (Fin j → ℤ) →+ W) (wL : ↥Jx ⊕ Fin r' → W) (w : W) :
    AddSubgroup (TorsorAlgebra p C Jx r') :=
  AddSubgroup.closure {x | ∃ (l : Fin j → ℤ) (s : S) (ap am : ↥Jx ⊕ Fin r' → ℕ), s ∈ 𝒜 l ∧
    wS l + ∑ v, ((ap v : ℤ) - (am v : ℤ)) • wL v = w ∧
    x * ∏ v, torsorVar p C Jx r' v ^ am v = ofChartRing p C Jx r' s * ∏ v, torsorVar p C Jx r' v ^ ap v}

def IsHomogeneousExpansionOnUsedCoords {j nB : ℕ} {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S)
    (wS : (Fin j → ℤ) →+ W) (wL : ↥C.xs ⊕ Fin r' → W) (τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB) : Prop :=
  (∀ d, τE.h.coeff d ∈ weightSubgroup p C C.xs r' 𝒜 wS wL 0) ∧
  ∀ w, ∀ x ∈ weightSubgroup p C C.xs r' 𝒜 wS wL w, ∃ (m : ℕ) (P : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r')),
    (∀ d, P.coeff d ∈ weightSubgroup p C C.xs r' 𝒜 wS wL w) ∧ τE.tau x * algebraMap _ _ τE.h ^ m = algebraMap _ _ P

def HasHomogeneousInvolution {j nB : ℕ} {W : Type} [AddCommGroup W] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S)
    (wS : (Fin j → ℤ) →+ W) (wL : ↥C.xs ⊕ Fin r' → W) (τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB)
    (h' : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r')) : Prop :=
  MvPolynomial.constantCoeff h' = 1 ∧ (∀ d, h'.coeff d ∈ weightSubgroup p C C.xs r' 𝒜 wS wL 0) ∧
    ∃ (r : Localization.Away τE.h →+* Localization.Away (τE.h * h'))
      (i : Localization.Away (τE.h * h') →+* Localization.Away (τE.h * h')),
      r.comp (algebraMap (MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r')) (Localization.Away τE.h)) =
        algebraMap (MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r')) (Localization.Away (τE.h * h')) ∧
      (∀ e, i (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r'))) = r (τE.tau e)) ∧
      (∀ c, i (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r'))) =
        -algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r'))) ∧
      i.comp i = RingHom.id _
end

def DescendedMapInheritsGrading (p : ℕ) [Fact p.Prime] : Prop := ∀ (n nB j : ℕ) (S : Type u) [CommRing S] (W : Type) [AddCommGroup W]
  (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) (wS : (Fin j → ℤ) →+ W) (wL' : Fin n ⊕ Fin r' → W)
  (wL : ↥C.xs ⊕ Fin r' → W) (τL : LocalTranslation p C r' nB) (pr : TorsorCoordRing p C r' →+* TorsorAlgebra p C C.xs r')
  (τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB), (∀ i : ↥C.xs, wL (Sum.inl i) = wL' (Sum.inl i.1)) →
  (∀ e, wL (Sum.inr e) = wL' (Sum.inr e)) → IsStandardProjection p C r' pr → IsDescent p pr τL τE →
  IsHomogeneousExpansion p C r' 𝒜 wS wL' τL → IsHomogeneousExpansionOnUsedCoords p C r' 𝒜 wS wL τE

def ExistsHomogeneousInvolutionOfGradedMonoid (p : ℕ) [Fact p.Prime] : Prop := ∀ (n nB j : ℕ) (S : Type u) [CommRing S] (W : Type) [AddCommGroup W]
  (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜] (wS : (Fin j → ℤ) →+ W)
  (wL : ↥C.xs ⊕ Fin r' → W) (τE : ZeroSectionNbhdMap (TorsorAlgebra p C C.xs r') nB), IsIdentityOnZeroSection τE → IsAdditiveInFiberCoords τE → IsHomogeneousExpansionOnUsedCoords p C r' 𝒜 wS wL τE →
  ∃ h', HasHomogeneousInvolution p C r' 𝒜 wS wL τE h'

def WeightSubgroupIsGraded (p : ℕ) [Fact p.Prime] : Prop := ∀ (n j : ℕ) (S : Type u) [CommRing S] (W : Type) [AddCommGroup W]
  (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Jx : Finset (Fin n)) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜]
  (wS : (Fin j → ℤ) →+ W) (wL : ↥Jx ⊕ Fin r' → W),
  (1 : TorsorAlgebra p C Jx r') ∈ weightSubgroup p C Jx r' 𝒜 wS wL 0 ∧
    ∀ w w' x y, x ∈ weightSubgroup p C Jx r' 𝒜 wS wL w → y ∈ weightSubgroup p C Jx r' 𝒜 wS wL w' → x * y ∈ weightSubgroup p C Jx r' 𝒜 wS wL (w + w')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
