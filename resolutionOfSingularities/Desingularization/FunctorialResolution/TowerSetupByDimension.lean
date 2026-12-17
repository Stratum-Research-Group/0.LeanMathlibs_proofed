import Desingularization.FunctorialResolution.TowerSetup.TowerSetup
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

attribute [local instance] globalSectionsAlgebra

abbrev pieceRing (A : Type u) [CommRing A] (e : FractionRing A) : Type u :=
  A ⧸ RingHom.ker ((algebraMap (FractionRing A) (Localization.Away e)).comp (algebraMap A (FractionRing A)))

abbrev pieceFractions (A : Type u) [CommRing A] (e : FractionRing A) : Type u := Localization.Away e

@[reducible] def pieceAlgebra (A : Type u) [CommRing A] (e : FractionRing A) : Algebra (pieceRing A e) (pieceFractions A e) :=
  (Ideal.Quotient.lift _ ((algebraMap (FractionRing A) (Localization.Away e)).comp (algebraMap A (FractionRing A)))
    (fun _ h => (RingHom.mem_ker).1 h)).toAlgebra

attribute [local instance] pieceAlgebra

structure TowerSetupByDimension {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) where
  hW : IsAffine W.scheme
  gen : R.IsGenericSingularPoint W w
  𝔞 : Ideal Γ(W.scheme, ⊤)
  norm : IsNormalizedTowerCenter R W 𝔞
  canon𝔞 : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔞.map b₁.f.appTop.hom = 𝔞.map b₂.f.appTop.hom
  ea : ℕ
  eb : ℕ
  hea : 1 ≤ ea
  heb : 1 ≤ eb
  Q : BigradedData Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))
  rees : IsReesData Q (𝔞 ^ ea * singularLocusIdeal R W ^ eb) (singularLocusIdeal R W)
  ιD : Type
  finD : Fintype ιD
  dim : ιD → ℕ
  eD : ιD → FractionRing Γ(W.scheme, ⊤)
  eD_mem : ∀ d, eD d ∈ Q.piece 0
  eD_idem : ∀ d, IsIdempotentElem (eD d)
  eD_orth : ∀ d d', d ≠ d' → eD d * eD d' = 0
  eD_sum : ∑ d, eD d = 1
  eD_dim : ∀ d (Qe : BigradedData Γ(W.scheme, ⊤) (Localization.Away (eD d))), IsRestriction Q (eD d) Qe → HasRelativeDimension k Qe (dim d)
  QD : ∀ d, BigradedData (pieceRing Γ(W.scheme, ⊤) (eD d)) (pieceFractions Γ(W.scheme, ⊤) (eD d))
  reesD : ∀ d, IsReesData (QD d) ((𝔞 ^ ea * singularLocusIdeal R W ^ eb).map (Ideal.Quotient.mk _)) ((singularLocusIdeal R W).map (Ideal.Quotient.mk _))
  q : ℕ
  m : ℕ
  dom : ∀ d, IsDomain (powerSubalgebra k (QD d).baseIdeal q)
  S : ∀ d, @Desingularization.FunctorialResolution.JetTubes.JetSetup k _ (pieceRing Γ(W.scheme, ⊤) (eD d)) (pieceFractions Γ(W.scheme, ⊤) (eD d)) _ _ _ _ (QD d) q m (dom d)
  S_dim : ∀ d, (S d).relativeDim = dim d
  T6 : ∀ d, @Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCover k _ (pieceRing Γ(W.scheme, ⊤) (eD d)) (pieceFractions Γ(W.scheme, ⊤) (eD d)) _ _ _ _ (QD d) q m (dom d)
    (S d)

end

end Desingularization.FunctorialResolution
