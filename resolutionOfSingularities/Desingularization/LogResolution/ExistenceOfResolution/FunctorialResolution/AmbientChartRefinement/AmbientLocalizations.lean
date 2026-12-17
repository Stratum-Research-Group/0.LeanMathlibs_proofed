import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.IsAmbientOver {p : ℕ} {V : Scheme.{u}} (χ χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C)
    (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p})) : Prop :=
  φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧ χ'.c = Spec.map (CommRingCat.ofHom φq) ≫ χ.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.EtaleRefinement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type} (B : ι → Set V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
  ∀ (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O),
    χ₁.IsStrict π B → χ₂.IsStrict π B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ →
  ∃ (S'' : Type u) (_ : CommRing S'') (_ : Algebra χ₁.S S'') (_ : Algebra.Etale χ₁.S S'')
    (φ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p}))
    (η : (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ₁ S'').equation p}) →+* (WittVector p O ⧸ Ideal.span {j₁ (χ₁.C.equation p)})),
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'').c = Spec.map (CommRingCat.ofHom φ) ≫ χ₂.c ∧
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ₁ S'').IsStrict π B ∧
    η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₁ S'') = Ideal.quotientMap (Ideal.span {j₁ (χ₁.C.equation p)}) j₁
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))) ∧
    ∀ x : χ₂.S, ∀ a : WittVector p O, Ideal.Quotient.mk _ a = η (φ (Ideal.Quotient.mk _ x)) →
      a - j₂ x ∈ Ideal.span {j₁ (χ₁.C.equation p)}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart {p : ℕ} {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S'']
    [Algebra.FormallyEtale χ.S S''] [Algebra.EssFiniteType χ.S S''] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart χ.n S'' where
  xs := χ.C.xs
  τ := (algebraMap χ.S S'').comp χ.C.τ
  etale := RingHom.FormallyEtale.comp χ.C.etale (RingHom.formallyEtale_algebraMap.2 inferInstance)
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ χ.C.eft (RingHom.essFiniteType_algebraMap.2 inferInstance)
  α := χ.C.α
  α_pos := χ.C.α_pos
  α_zero := χ.C.α_zero
  g := algebraMap χ.S S'' χ.C.g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.IsAmbientLocalization {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} {O : Type u} [CommRing O] (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O) (S'' : Type u) [CommRing S''] [Algebra χ₁.S S''] [Algebra.FormallyEtale χ₁.S S'']
    [Algebra.EssFiniteType χ₁.S S''] (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₂.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'')) (j'' : S'' →+* WittVector p O) : Prop :=
  j''.comp (algebraMap χ₁.S S'') = j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomain χ₂.C j₂ (j''.comp Φ.Φ) ∧
  ∃ (φ₂ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p}))
    (φ₁ : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'').equation p})),
    φ₂.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
    φ₁.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (algebraMap χ₁.S S'') ∧
    Spec.map (CommRingCat.ofHom φ₂) ≫ χ₂.c = Spec.map (CommRingCat.ofHom φ₁) ≫ χ₁.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientRefinementLocal (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type} (B : ι → Set V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
  ∀ (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O) (j₂ : χ₂.S →+* WittVector p O),
    χ₁.IsStrict π B → χ₂.IsStrict π B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ →
  ∃ (S'' : Type u) (_ : CommRing S'') (_ : Algebra χ₁.S S'') (_ : Algebra.FormallyEtale χ₁.S S'')
    (_ : Algebra.EssFiniteType χ₁.S S'') (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₂.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.extendChart χ₁ S'')) (j'' : S'' →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.IsAmbientLocalization χ₁ χ₂ j₁ j₂ S'' Φ j''

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
