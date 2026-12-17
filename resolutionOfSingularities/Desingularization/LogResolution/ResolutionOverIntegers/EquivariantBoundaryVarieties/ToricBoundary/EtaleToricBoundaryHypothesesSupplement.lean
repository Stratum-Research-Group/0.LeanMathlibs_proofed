import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
section
universe u

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (p : k) (S : Type u)
    [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] (z : Ideal S) [z.IsPrime] (FF : S) :
    Prop where
  dom : IsDomain k
  noethk : IsNoetherianRing k
  p0 : p ≠ 0
  pmax : (Ideal.span {p}).IsMaximal
  toric : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q
  tower : IsScalarTower (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  etale : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S
  FFz : FF ∈ z
  bdry : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z).Nonempty
  sub_const_mem_monomialIdeal : FF - _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q S p ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z)

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.KrullDimLocalizationQuotientFormula : Prop := ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (p : k) (S : Type u) [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] (z : Ideal S) [z.IsPrime] (FF : S),
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF →
  ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationQuotient z FF) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.rankModSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.unitFace k Q S z) : ℕ) : WithBot ℕ∞) +
    ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z ⧸ (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) p} ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.QuotientIsRegularOfEtale : Prop := ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (p : k) (S : Type u) [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] (z : Ideal S) [z.IsPrime] (FF : S),
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF →
  IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z ⧸ (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) p} ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z))) ∧
  ∃ (c' : ℕ) (y : Fin c' → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z),
    Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) p} ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z) ⊔ Ideal.span (Set.range y) =
      IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) ∧
    ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z ⧸ (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) p} ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LocalizationAt z) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.nonUnitExponents k Q S z))) = (c' : WithBot ℕ∞)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses : Prop := ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (p : k) (S : Type u) [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] (z : Ideal S) [z.IsPrime] (FF : S),
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundaryHypotheses k Q c p S z FF → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatToricBoundaryHypotheses k Q p S z FF

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
