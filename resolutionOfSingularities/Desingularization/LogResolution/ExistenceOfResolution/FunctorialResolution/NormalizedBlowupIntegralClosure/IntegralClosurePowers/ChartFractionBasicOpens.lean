import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.ReesGrading
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_mem_opensRange_chart {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(_root_.Desingularization.Blowup.affineBlowup I)) :
    ∃ c : ↥I, p ∈ (_root_.Desingularization.Blowup.affineBlowupChart I c).opensRange := by
  have hcov : (⨆ c : ↥I, (_root_.Desingularization.Blowup.affineBlowupChart I c).opensRange) = ⊤ := by
    simp only [_root_.Desingularization.Blowup.opensRange_affineBlowupChart_eq_basicOpen]
    exact _root_.Desingularization.Blowup.iSup_proj_basicOpen_reesGenerator_eq_top I
  have hp : p ∈ (⨆ c : ↥I, (_root_.Desingularization.Blowup.affineBlowupChart I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isLocalizationElem_eq_chartFraction {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (_root_.Desingularization.Blowup.reesGenerator_mem_reesGrading I c) (_root_.Desingularization.Blowup.reesGenerator_mem_reesGrading I a)
      = _root_.Desingularization.Blowup.chartFraction I c a := by
  apply HomogeneousLocalization.val_injective
  rw [_root_.Desingularization.Blowup.chartFraction_eq_mk]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_preimage_basicOpen {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)) :
    _root_.Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
        ((_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)))).Opens)
      ≤ _root_.Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (_root_.Desingularization.Blowup.affineBlowupChart I c).appLE (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ⊤ e
      = ((_root_.Desingularization.Blowup.affineBlowupChart I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((_root_.Desingularization.Blowup.affineBlowupChart I c).appIso ⊤).hom).hom ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)))).inv.hom z := by
    rw [_root_.Desingularization.Blowup.chartSectionsIso_hom_apply]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)))).inv.hom z))
      ((_root_.Desingularization.Blowup.affineBlowupChart I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c)))).basicOpen
        (((_root_.Desingularization.Blowup.affineBlowupChart I c).appLE (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ⊤ e).hom
          ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom z))
      = ⊤ ⊓ _root_.Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
          ((_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (_root_.Desingularization.Blowup.affineBlowupChart I c) ⊤ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) e
      ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.basicOpen_chartFraction_le {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom (_root_.Desingularization.Blowup.chartFraction I c a))
      ≤ (_root_.Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  have hpre : _root_.Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I a).opensRange
      = PrimeSpectrum.basicOpen (_root_.Desingularization.Blowup.chartFraction I c a) := by
    rw [_root_.Desingularization.Blowup.opensRange_affineBlowupChart_eq_basicOpen, _root_.Desingularization.Blowup.affineBlowupChart_eq_awayι,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isLocalizationElem_eq_chartFraction I c a]
    exact Proj.awayι_preimage_basicOpen (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator_mem_reesGrading I c) Nat.one_pos
      (_root_.Desingularization.Blowup.reesGenerator_mem_reesGrading I a) Nat.one_pos
  intro p hp
  have hsub : (_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom (_root_.Desingularization.Blowup.chartFraction I c a))
      ≤ _root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have hq2 : q ∈ _root_.Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
      ((_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom (_root_.Desingularization.Blowup.chartFraction I c a))) := hp
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_preimage_basicOpen, ← hpre] at hq2
  rw [← hq]
  exact hq2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chart_of_chartFraction_not_mem {R : Type u} [CommRing R] (I : Ideal R) (c a : ↥I)
    (q : Spec (CommRingCat.of (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c))))
    (hq : _root_.Desingularization.Blowup.chartFraction I c a ∉ q.asIdeal) :
    (_root_.Desingularization.Blowup.affineBlowupChart I c).base q ∈ (_root_.Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.basicOpen_chartFraction_le I c a
  have h : q ∈ _root_.Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
      ((_root_.Desingularization.Blowup.affineBlowup I).basicOpen ((_root_.Desingularization.Blowup.chartSectionsIso I c).hom.hom (_root_.Desingularization.Blowup.chartFraction I c a))) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_preimage_basicOpen]; exact hq
  exact h

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
