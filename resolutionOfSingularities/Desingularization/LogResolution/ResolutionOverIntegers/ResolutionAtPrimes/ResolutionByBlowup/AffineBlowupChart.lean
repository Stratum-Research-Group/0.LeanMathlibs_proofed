import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem exists_mem_opensRange_affineBlowupChart {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(Desingularization.Blowup.affineBlowup I)) :
    ∃ c : ↥I, p ∈ (Desingularization.Blowup.affineBlowupChart I c).opensRange := by
  have hcov : (⨆ c : ↥I, (Desingularization.Blowup.affineBlowupChart I c).opensRange) = ⊤ := by
    simp only [Desingularization.Blowup.opensRange_affineBlowupChart_eq_basicOpen]
    exact Desingularization.Blowup.iSup_proj_basicOpen_reesGenerator_eq_top I
  have hp : p ∈ (⨆ c : ↥I, (Desingularization.Blowup.affineBlowupChart I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

theorem isLocalizationElem_eq_chartFraction {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (Desingularization.Blowup.reesGenerator_mem_reesGrading I c) (Desingularization.Blowup.reesGenerator_mem_reesGrading I a)
      = Desingularization.Blowup.chartFraction I c a := by
  apply HomogeneousLocalization.val_injective
  rw [Desingularization.Blowup.chartFraction_eq_mk]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

theorem affineBlowupChart_preimage_basicOpen {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)) :
    Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
        ((Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)))).Opens)
      ≤ Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (Desingularization.Blowup.affineBlowupChart I c).appLE (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ⊤ e
      = ((Desingularization.Blowup.affineBlowupChart I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((Desingularization.Blowup.affineBlowupChart I c).appIso ⊤).hom).hom ((Desingularization.Blowup.chartSectionsIso I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)))).inv.hom z := by
    rw [Desingularization.Blowup.chartSectionsIso_hom_apply]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)))).inv.hom z))
      ((Desingularization.Blowup.affineBlowupChart I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)))).basicOpen
        (((Desingularization.Blowup.affineBlowupChart I c).appLE (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ⊤ e).hom
          ((Desingularization.Blowup.chartSectionsIso I c).hom.hom z))
      = ⊤ ⊓ Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
          ((Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (Desingularization.Blowup.affineBlowupChart I c) ⊤ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) e
      ((Desingularization.Blowup.chartSectionsIso I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

theorem basicOpen_chartFraction_le_opensRange {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom (Desingularization.Blowup.chartFraction I c a))
      ≤ (Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  have hpre : Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart I a).opensRange
      = PrimeSpectrum.basicOpen (Desingularization.Blowup.chartFraction I c a) := by
    rw [Desingularization.Blowup.opensRange_affineBlowupChart_eq_basicOpen, Desingularization.Blowup.affineBlowupChart_eq_awayι,
      ← isLocalizationElem_eq_chartFraction I c a]
    exact Proj.awayι_preimage_basicOpen (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator_mem_reesGrading I c) Nat.one_pos
      (Desingularization.Blowup.reesGenerator_mem_reesGrading I a) Nat.one_pos
  intro p hp
  have hsub : (Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom (Desingularization.Blowup.chartFraction I c a))
      ≤ Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have hq2 : q ∈ Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
      ((Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom (Desingularization.Blowup.chartFraction I c a))) := hp
  rw [affineBlowupChart_preimage_basicOpen, ← hpre] at hq2
  rw [← hq]
  exact hq2

theorem mem_opensRange_affineBlowupChart_of_chartFraction_not_mem {R : Type u} [CommRing R] (I : Ideal R) (c a : ↥I)
    (q : Spec (CommRingCat.of (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c))))
    (hq : Desingularization.Blowup.chartFraction I c a ∉ q.asIdeal) :
    (Desingularization.Blowup.affineBlowupChart I c).base q ∈ (Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  apply basicOpen_chartFraction_le_opensRange I c a
  have : q ∈ Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
      ((Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom (Desingularization.Blowup.chartFraction I c a))) := by
    rw [affineBlowupChart_preimage_basicOpen]; exact hq
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
