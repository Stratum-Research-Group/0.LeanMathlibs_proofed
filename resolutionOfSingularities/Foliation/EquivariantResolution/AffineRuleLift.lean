import Foliation.EquivariantResolution.ExtractionLift

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem affineRuleLiftsDerivations_of_maxOrderReductionLiftsEveryStage (hA : MaxOrderReductionLiftsEveryStage.{u}) : AffineRuleLiftsDerivations.{u} := by
  intro k _ _ Y p _ _ _ _ θ
  let S := ExtractSetup.ofAffine kollarPrincipalization.{u} affineEmbedsInAffineSpace emptyFamilyIsSNCPosition
    affineSpaceIsSmooth k Y p
  have h : S.IsExtractionBlowup := extractionWorks_kollarPrincipalization k Y p
  have hN : ∀ i, i ≤ S.len → AlgebraicGeometry.IsNoetherian (S.level i) := fun i hi =>
    extractAmbientNoetherian kollarPrincipalization.{u} affineEmbedsInAffineSpace emptyFamilyIsSNCPosition
      affineSpaceIsSmooth k Y p i hi
  show LiftsAlongBlowupSeq (S.prunedSeq h) p θ
  refine derivationsLiftAlongExtraction k Y p S h hN ?_ θ
  intro θa hθa
  haveI := S.ambient_smooth
  have e : S.ambientSeq = ((kollarRules blowupRestrictsToClosedSubscheme).bodySeq k S.ambient S.ambientStruct
      (Scheme.Hom.ker S.emb) []).toBlowupSeq :=
    AlgorithmRules.principalization_toBlowupSeq _ radicalCenterProp k _ _ _ S.emb_nonzeroOnComponents [] S.ambient_snc
  rw [e]
  have hV := markedTripleOf_valid k S.ambient S.ambientStruct (Scheme.Hom.ker S.emb) S.emb_nonzeroOnComponents []
    S.ambient_snc
  exact hA blowupRestrictsToClosedSubscheme (schemeDim S.ambient) _ hV le_rfl θa hθa
    (fun D hD => absurd hD List.not_mem_nil)

end Foliation.EquivariantResolution
