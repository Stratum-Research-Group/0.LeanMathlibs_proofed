import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem exists_mem_opensRange_blowupChart {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(Desingularization.Blowup.affineBlowup I)) :
    ∃ c : ↥I, p ∈ (Desingularization.Blowup.affineBlowupChart I c).opensRange := by
  have htop := AlgebraicGeometry.Proj.iSup_basicOpen_eq_top (Desingularization.Blowup.reesGrading I)
    (Desingularization.Blowup.reesGenerator I) (Desingularization.Blowup.reesGrading_irrelevant_le_span I)
  have hp : (p : ↥(AlgebraicGeometry.Proj (Desingularization.Blowup.reesGrading I))) ∈
      ⨆ i, AlgebraicGeometry.Proj.basicOpen (Desingularization.Blowup.reesGrading I)
        (Desingularization.Blowup.reesGenerator I i) := by
    rw [htop]; trivial
  obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  refine ⟨c, ?_⟩
  rw [Desingularization.Blowup.opensRange_affineBlowupChart_eq_basicOpen]
  exact hc

theorem isLocalizationElem_eq_chartFraction {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (Desingularization.Blowup.reesGenerator_mem_reesGrading I c) (Desingularization.Blowup.reesGenerator_mem_reesGrading I a)
      = Desingularization.Blowup.chartFraction I c a := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, Desingularization.Blowup.chartFraction,
    HomogeneousLocalization.val_mk, pow_one]

theorem blowupChart_preimage_basicOpen {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c)) :
    Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
        ((Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  rw [Desingularization.Blowup.chartSectionsIso_hom_apply, ← Scheme.image_basicOpen,
    Scheme.Hom.preimage_image_eq, basicOpen_eq_of_affine]

private theorem blowupChart_base_mem_opensRange_aux {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I)
    (q : Spec (CommRingCat.of (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I)
      (Desingularization.Blowup.reesGenerator I c))))
    (hq : Desingularization.Blowup.chartFraction I c a ∉ q.asIdeal) :
    (Desingularization.Blowup.affineBlowupChart I c).base q ∈
      (Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  have hpre := AlgebraicGeometry.Proj.awayι_preimage_basicOpen (Desingularization.Blowup.reesGrading I)
    (Desingularization.Blowup.reesGenerator_mem_reesGrading I c) Nat.one_pos
    (Desingularization.Blowup.reesGenerator_mem_reesGrading I a) Nat.one_pos
  rw [isLocalizationElem_eq_chartFraction] at hpre
  have hq' : q ∈ PrimeSpectrum.basicOpen (Desingularization.Blowup.chartFraction I c a) := hq
  rw [← hpre] at hq'
  rw [Desingularization.Blowup.opensRange_affineBlowupChart_eq_basicOpen]
  exact hq'

theorem basicOpen_chartFraction_le_opensRange {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (Desingularization.Blowup.affineBlowup I).basicOpen ((Desingularization.Blowup.chartSectionsIso I c).hom.hom (Desingularization.Blowup.chartFraction I c a))
      ≤ (Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  intro x hx
  obtain ⟨q, -, rfl⟩ : x ∈ Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤ :=
    Scheme.basicOpen_le _ _ hx
  apply blowupChart_base_mem_opensRange_aux
  have hq : q ∈ Desingularization.Blowup.affineBlowupChart I c ⁻¹ᵁ
      (Desingularization.Blowup.affineBlowup I).basicOpen
        ((Desingularization.Blowup.chartSectionsIso I c).hom.hom
          (Desingularization.Blowup.chartFraction I c a)) := hx
  rw [blowupChart_preimage_basicOpen] at hq
  exact hq

theorem mem_opensRange_blowupChart_of_chartFraction_not_mem {R : Type u} [CommRing R] (I : Ideal R) (c a : ↥I)
    (q : Spec (CommRingCat.of (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c))))
    (hq : Desingularization.Blowup.chartFraction I c a ∉ q.asIdeal) :
    (Desingularization.Blowup.affineBlowupChart I c).base q ∈ (Desingularization.Blowup.affineBlowupChart I a).opensRange := by
  exact blowupChart_base_mem_opensRange_aux I c a q hq

end Desingularization.FunctorialResolution.IntegralClosurePowers
