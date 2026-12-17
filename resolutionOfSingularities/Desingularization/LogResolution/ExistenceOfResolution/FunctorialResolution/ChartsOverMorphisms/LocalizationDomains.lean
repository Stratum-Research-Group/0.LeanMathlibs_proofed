import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleNeighborhoodLift : Prop :=
  ∀ (S : Type u) [CommRing S] (e : S) (P : Scheme.{u}) (g : P ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {e}))), Etale g →
  ∀ q : P, ∃ (S'' : Type u) (_ : CommRing S'') (_ : Algebra S S'') (_ : Algebra.Etale S S''),
    ∀ (e'' : S'') (qm : (S ⧸ Ideal.span {e}) →+* (S'' ⧸ Ideal.span {e''})), e'' = algebraMap S S'' e →
      qm.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (algebraMap S S'') →
      ∃ h : Spec (CommRingCat.of (S'' ⧸ Ideal.span {e''})) ⟶ P,
        h ≫ g = Spec.map (CommRingCat.ofHom qm) ∧ q ∈ Set.range h.base ∧
        (IsOpenImmersion g → IsOpenImmersion (Spec.map (CommRingCat.ofHom qm)))

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' T : Type u) [CommRing S''] [CommRing T] [Algebra χ.S S'']
  [Algebra S'' T] [Algebra χ.S T] [IsScalarTower χ.S S'' T] [Algebra.Etale χ.S S''] [Algebra.Etale χ.S T]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap : (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}) →+* (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ T).equation p}) :=
  Ideal.quotientMap _ (algebraMap S'' T) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining,
      ← IsScalarTower.algebraMap_apply]
    exact Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' T).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ T (p := p) := by
  ext x
  simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap, Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply]

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomain (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S''] (w : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').Domain),
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').c.base w ∈ (X.π.support : Set X.V) →
  ∃ (h : S'') (w₂ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)).Domain),
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away h)))).base w₂ = w ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away h)))) ∧
    IsDomain (Localization.Away h ⧸ Ideal.span {((p : ℕ) : Localization.Away h)}) ∧
    IsDomain (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p})

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
