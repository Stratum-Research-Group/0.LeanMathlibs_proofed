import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TowerActions
import Desingularization.FunctorialResolution.JetTubes.SubalgebraMembership.DeterminantsAndInverses
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

private theorem normalChart_det_coordinates_isUnit_away (R1 : Type u) [CommRing R1] :
    IsUnit ((Matrix.of fun a b : Fin S.jetData.rank => algebraMap (MvPolynomial S.FrameVariables R1) (Localization.Away (S.frameDeterminant R1))
        (MvPolynomial.X (Sum.inl (a, b)))).det *
      algebraMap (MvPolynomial S.FrameVariables R1) (Localization.Away (S.frameDeterminant R1)) (MvPolynomial.X (Sum.inr (Sum.inl ())))) :=
  SubalgebraMembership.isUnit_det_mul_of_away (Matrix.of fun a b : Fin S.jetData.rank => (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables R1))
    (MvPolynomial.X (Sum.inr (Sum.inl ())))
    (Localization.isLocalization : IsLocalization.Away (S.frameDeterminant R1) (Localization.Away (S.frameDeterminant R1)))

private theorem normalChart_coordMap_eq_zero_of_mem (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.quotientIdealI) : S.coefficientMap p = 0 :=
  (S.quotient.2.2.2.2.2.2.2.1).1 p hp

private theorem normalChart_mem_ideal_of_mem_generators (p : MvPolynomial (Fin S.L) k) (hp : p ∈ (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k))) :
    p ∈ S.quotientIdealI :=
  (Classical.choose_spec (IsNoetherian.noetherian S.quotientIdealI)) ▸ Submodule.subset_span hp

private theorem normalChart_parameter_ne_zero : S.tCoordinate ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero (Sum.inr (Sum.inl ()) : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)
    ((IsFractionRing.injective (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField) (h.trans (map_zero _).symm))

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra
attribute [local irreducible] EtaleCoordinateChart.ambientChart powerSubalgebra BigradedData.bigradedAlgebra

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

private theorem normalChart_det_coordinates_isUnit : IsUnit ((Matrix.of fun a b : Fin S.jetData.rank => S.frameVariable TA g Jm (Sum.inl (a, b))).det *
    S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))) :=
  S.normalChart_det_coordinates_isUnit_away (S.TubeChartAlgebra TA g Jm)

variable (hu : S.FrameDenominatorIsUnit TA g Jm)

private theorem normalChart_fractionMap_algebraMap (a : k) :
    S.frameChartRingLift TA g Jm hu (algebraMap k (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) a) = algebraMap k (S.FrameChartField TA g Jm) a := by
  unfold frameChartRingLift
  exact SubalgebraMembership.lift_algebraMap_base _ _ _ hu
    (fun b => (IsScalarTower.algebraMap_apply k (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) b).symm) a

variable [IsDomain (S.FrameChartAlgebra TA g Jm)] (hf : S.frameFactor TA g Jm ≠ 0)

private theorem normalChart_algebraMap_mem_range (b : S.FrameChartAlgebra TA g Jm) :
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) b ∈ (S.awayToFractionField TA g Jm hf).range :=
  (AlgHom.mem_range _).mpr ⟨_, S.awayToFractionField_algebraMap TA g Jm hf b⟩

private theorem normalChart_unit_inv_mem_range :
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameFactor TA g Jm))⁻¹ ∈ (S.awayToFractionField TA g Jm hf).range :=
  SubalgebraMembership.inv_mem_range_of_away' (S.frameFactor TA g Jm) (S.awayToFractionField TA g Jm hf) (S.awayToFractionField_algebraMap TA g Jm hf)

private theorem normalChart_fractionPoly_mem_range (p : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) :
    S.frameChartPolyEval TA g Jm p ∈ (S.awayToFractionField TA g Jm hf).range := by
  unfold frameChartPolyEval
  exact SubalgebraMembership.eval₂Hom_mem ((algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)).comp ((S.toFrameChartAlgebra TA g Jm).comp
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C))) _ _ (fun _ => S.normalChart_algebraMap_mem_range TA g Jm hf _)
    (fun o => by cases o <;> exact S.normalChart_algebraMap_mem_range TA g Jm hf _) p

private theorem normalChart_denominator_inv_mem_range : (S.frameChartPolyEval TA g Jm ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank))
    (powerSubalgebra k Q.baseIdeal q)) * (Matrix.of fun a b : Fin S.jetData.rank => (MvPolynomial.X (some (a, b)) :
      MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det * MvPolynomial.C S.f))⁻¹ ∈
    (S.awayToFractionField TA g Jm hf).range := by
  unfold frameChartPolyEval
  exact SubalgebraMembership.inv_det_mul_const_mem _ _ (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) _ (S.normalChart_algebraMap_mem_range TA g Jm hf)
    (Matrix.of fun a b : Fin S.jetData.rank => S.frameVariable TA g Jm (Sum.inl (a, b))) (S.frameVariable TA g Jm (Sum.inr (Sum.inl ())))
    (S.frameFactor TA g Jm) S.f rfl (fun _ _ => rfl) rfl (S.normalChart_det_coordinates_isUnit TA g Jm) (S.normalChart_unit_inv_mem_range TA g Jm hf)

private theorem normalChart_fractionMap_mem_range (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :
    S.frameChartRingLift TA g Jm hu z ∈ (S.awayToFractionField TA g Jm hf).range := by
  unfold frameChartRingLift
  exact SubalgebraMembership.lift_mem_of_map_mem _ (S.frameChartPolyEval TA g Jm) hu _ (S.normalChart_fractionPoly_mem_range TA g Jm hf) (S.normalChart_denominator_inv_mem_range TA g Jm hf) z

private theorem normalChart_psiCoord_mem_range (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    S.coordinateImage TA g Jm hu v ∈ (S.awayToFractionField TA g Jm hf).range := by
  unfold coordinateImage
  exact Sum.casesOn (motive := fun v => Sum.elim
    (fun l => S.frameChartRingLift TA g Jm hu (S.coefficientMap (MvPolynomial.X l)) +
      algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l))))
    (Sum.elim (fun _ => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm))
      (fun j' => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
        (∑ l, S.tubeCoordinate TA g Jm l * S.frameVariable TA g Jm (Sum.inl (l, j'))))) v ∈ (S.awayToFractionField TA g Jm hf).range) v
    (fun _ => add_mem (S.normalChart_fractionMap_mem_range TA g Jm hu hf _) (S.normalChart_algebraMap_mem_range TA g Jm hf _))
    (fun w => Sum.casesOn (motive := fun w => Sum.elim (fun _ => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm))
      (fun j' => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
        (∑ l, S.tubeCoordinate TA g Jm l * S.frameVariable TA g Jm (Sum.inl (l, j')))) w ∈ (S.awayToFractionField TA g Jm hf).range) w
      (fun _ => S.normalChart_algebraMap_mem_range TA g Jm hf _) (fun _ => S.normalChart_algebraMap_mem_range TA g Jm hf _))

private theorem normalChart_fractionMap_constant (a : k) : S.frameChartRingLift TA g Jm hu (S.coefficientMap (MvPolynomial.C a)) = algebraMap k (S.FrameChartField TA g Jm) a :=
  (congrArg (S.frameChartRingLift TA g Jm hu) (S.coefficientMap.commutes a)).trans (S.normalChart_fractionMap_algebraMap TA g Jm hu a)

private theorem normalChart_aeval_eq_zero_of_mem_ideal (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.quotientIdealI) :
    MvPolynomial.aeval (fun l => S.frameChartRingLift TA g Jm hu (S.coefficientMap (MvPolynomial.X l))) p = 0 :=
  SubalgebraMembership.aeval_eq_zero_of S.coefficientMap (S.frameChartRingLift TA g Jm hu) (S.normalChart_fractionMap_constant TA g Jm hu) p (S.normalChart_coordMap_eq_zero_of_mem p hp)

private theorem normalChart_psiCoord_inl (l : Fin S.L) : S.coordinateImage TA g Jm hu (Sum.inl l) =
    S.frameChartRingLift TA g Jm hu (S.coefficientMap (MvPolynomial.X l)) +
      algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) := rfl

private theorem normalChart_algebraMap_parameter_pow_mul (l : Fin S.L) :
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) =
      algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M) *
        algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) := map_mul _ _ _

private theorem normalChart_algebraMap_parameter_pow : algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm) ^ S.M =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M) := (map_pow _ _ _).symm

variable (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))

private theorem normalChart_psi_algebraMap (p : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    S.coordinateFieldMap TA g Jm hu hinj (algebraMap _ S.AmbientFunctionField p) = S.coordinatePolyMap TA g Jm hu p :=
  SubalgebraMembership.liftAlgHom_algebraMap hinj p

private theorem normalChart_psi_coordinate (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    S.coordinateFieldMap TA g Jm hu hinj (S.ambientCoordinate v) = S.coordinateImage TA g Jm hu v :=
  (S.normalChart_psi_algebraMap TA g Jm hu hinj (MvPolynomial.X v)).trans (MvPolynomial.aeval_X _ _)

private theorem normalChart_psi_constantEmbedding (p : MvPolynomial (Fin S.L) k) :
    S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding p) = MvPolynomial.aeval (S.coordinateImage TA g Jm hu) (MvPolynomial.rename Sum.inl p) :=
  S.normalChart_psi_algebraMap TA g Jm hu hinj (MvPolynomial.rename Sum.inl p)

private theorem normalChart_psi_ideal_element_eq_pow_mul (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.quotientIdealI) :
    ∃ w ∈ (S.awayToFractionField TA g Jm hf).range, S.coordinateFieldMap TA g Jm hu hinj (S.baseEmbedding p) =
      algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M) * w :=
  SubalgebraMembership.exists_mul_eq_of_eval_zero_of_eq (S.awayToFractionField TA g Jm hf).range (S.coordinateImage TA g Jm hu) Sum.inl
    (fun l => S.frameChartRingLift TA g Jm hu (S.coefficientMap (MvPolynomial.X l)))
    (fun l => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M * S.frameVariable TA g Jm (Sum.inr (Sum.inr l))))
    (fun l => algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inr (Sum.inr l))))
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M)) (fun _ => S.normalChart_fractionMap_mem_range TA g Jm hu hf _)
    (fun _ => S.normalChart_algebraMap_mem_range TA g Jm hf _) (S.normalChart_algebraMap_mem_range TA g Jm hf _) (S.normalChart_psiCoord_inl TA g Jm hu) (S.normalChart_algebraMap_parameter_pow_mul TA g Jm) p
    (S.normalChart_aeval_eq_zero_of_mem_ideal TA g Jm hu p hp) _ (S.normalChart_psi_constantEmbedding TA g Jm hu hinj p)

private theorem normalChart_base_le_range : S.baseAlgebra ≤ (S.awayToFractionField TA g Jm hf).range.comap (S.coordinateFieldMap TA g Jm hu hinj) :=
  SubalgebraMembership.adjoin_le_comap_of_eq_of_pow_eq (S.coordinateFieldMap TA g Jm hu hinj) (S.awayToFractionField TA g Jm hf).range S.baseAlgebra S.ambientCoordinate S.baseEmbedding S.tCoordinate S.M
    (S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)) rfl (S.coordinateImage TA g Jm hu)
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm))
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.tubeParameter TA g Jm ^ S.M)) (S.normalChart_psi_coordinate TA g Jm hu hinj)
    (S.normalChart_psiCoord_mem_range TA g Jm hu hf) S.normalChart_parameter_ne_zero (S.normalChart_psi_coordinate TA g Jm hu hinj _) (S.normalChart_algebraMap_parameter_pow TA g Jm)
    (fun p hp => S.normalChart_psi_ideal_element_eq_pow_mul TA g Jm hu hf hinj p (S.normalChart_mem_ideal_of_mem_generators p hp))

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.normal_coordinates_mem_chart_range [IsIntegrallyClosed (S.FrameChartAlgebra TA g Jm)] :
    ∀ x ∈ S.normalizedBaseAlgebra, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hf).range := fun _ hx =>
  SubalgebraMembership.normalize_le_comap (S.coordinateFieldMap TA g Jm hu hinj) S.baseAlgebra (S.awayToFractionField TA g Jm hf).range (S.normalChart_base_le_range TA g Jm hu hf hinj)
    (fun _ hy => SubalgebraMembership.mem_range_of_isIntegral hf (S.awayToFractionField TA g Jm hf) (S.awayToFractionField_algebraMap TA g Jm hf) hy) hx

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
