import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.IsometricExtensions.HullExpansionSupNorm
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.FiberSystems.HullExistence
open Desingularization.LogResolution.FiberSystems

theorem hullExistsOfTriviallyValuedPBasis_of_coeffSubfield {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    (hA : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.SupNormAttainedOfCoeffSubfield k p) (hD : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.DenseOrbitOfCoeffSubfield k p) (hG : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsReductionGeneratorsOfCoeffSubfield k p)
    (hE : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsHullOfCoeffSubfield k p) (hF : FiberSystemBaseChangeAndVolume k p) : HullExistsOfTriviallyValuedPBasis k p := by
  intro L P _ _ _ _ _ _ m l tb y η Ψ hbig hpb hfib hsm κM e0 e'' s0 ss ρ hρ hpbs hs0 hess htriv hH3 hJ hcc
    Q _ _ _ i hQ hi hcard Ψ' hΨ'
  have hAP : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.HasTriviallyValuedCoeffSubfield k p (IntermediateField.adjoin k (Set.range tb)) η Ψ :=
    ⟨κM, e0, e'', s0, ss, ρ, hρ, hpbs, hs0, hess, htriv, hH3⟩
  have hRel : IsRelativePBasis (IntermediateField.adjoin k (Set.range tb)) y := by
    refine ⟨l, tb, rfl, ?_⟩
    unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
    rw [ringExpChar.eq L p]
    exact hpb
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := ⟨hsm.2, hsm.1⟩
  obtain ⟨hbc, -, -, -⟩ := hF L P m _ y η Ψ hbig hRel hfib hSm
  obtain ⟨Ψ'', hΨ'', hfib''⟩ := hbc Q i hi
  have e : Ψ'' = Ψ' := AlgHom.ext fun h => by rw [hΨ'', hΨ']
  subst e
  obtain ⟨hJ', hdense⟩ := hD L P m l tb y η Ψ hbig hpb hfib hsm hAP hJ hcc Q i hQ hi hcard Ψ'' hΨ''
  have hSmQ := Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η i hi hSm
  have hsmQ : Cardinal.aleph0 < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) ∧ #(Set.range (i.comp η)) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q) :=
    ⟨hSmQ.2, hSmQ.1⟩
  have hAPQ : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.HasTriviallyValuedCoeffSubfield k p (IntermediateField.adjoin k (Set.range tb))
      (i.comp η) Ψ'' := by
    refine ⟨κM, e0, e'', s0, ss, ρ, hρ, hpbs, hs0, hess, fun c hc => ?_, fun b => ?_⟩
    · rw [AlgHom.comp_apply, hi]; exact htriv c hc
    · have hx : Ψ'' (ss b : L) - C ((i.comp η) (ss b : L)) =
          map (i : P →+* Q) (Ψ (ss b : L) - C (η (ss b : L))) := by
        rw [map_sub, MvPowerSeries.map_C, hΨ'']; rfl
      rw [hx, Desingularization.LogResolution.FiberSystems.TranslationComposition.supNorm_map_of_isIsometric (i := (i : P →+* Q)) hi]
      exact hH3 b
  obtain ⟨hv, hgen⟩ := hG L Q m l tb y (i.comp η) Ψ'' hQ hpb hfib'' hsmQ hAPQ hJ' hdense
  have hatt := hA L Q m l tb y (i.comp η) Ψ'' hQ hpb hfib'' hsmQ hAPQ hJ'
  have hcc' : NormCoeffLt (i.comp η) Ψ'' := fun h hh I hI => by
    rw [hΨ'', coeff_map, AlgHom.comp_apply]
    show ‖i (coeff I (Ψ h))‖ < ‖i (η h)‖
    rw [hi, hi]; exact hcc h hh I hI
  obtain ⟨H, -⟩ := hE L Q m l tb y (i.comp η) Ψ'' hQ hpb hfib'' hsmQ hAPQ hcc' hatt hv hgen
  exact ⟨H⟩

end Desingularization.LogResolution.FiberSystems.HullExistence
