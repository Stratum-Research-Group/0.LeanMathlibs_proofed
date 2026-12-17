import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.MonomialCoordinateCount
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.ImageChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} (C : LogCoordinateSystem η)

theorem numResidueCoords_eq_residueTrdeg [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (hK : Algebra.EssFiniteType k K)
    (hC : C.IsChart) : C.d = Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) L) := by
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := PullbackChart.isTrivialOnBase_normValuation hP
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality (k := k) hw
  apply le_antisymm
  · exact LocalMonomialization.le_resTrdeg_of_resIndep hw hA (essFiniteType_imageField hL hK) (fun i => (hL _).2 ⟨_, rfl⟩) (algebraicIndependentResidues_residueCoord C hP)
  · obtain ⟨κ, _, _, ρ, -, hρ⟩ := LocalMonomialization.exists_surjective_residue_algHom hw
    let W'' : Fin C.d → valuationSubalgebra hw := fun l => ⟨P (C.W l), le_of_eq ((normValuation_map_eq_one_iff hP _).2 (toFun_residueCoord_eq_one C l))⟩
    have hz : AlgebraicIndependent k (fun l => ρ (W'' l)) :=
      (LocalMonomialization.resIndep_iff_algebraicIndependent_residue hw ρ hρ W'').1 (algebraicIndependentResidues_residueCoord C hP)
    refine Charts.GaussExtensionInvariants.resTrdeg_le_of_hasResidueIn hρ hA (essFiniteType_imageField hL hK) (fun l => ρ (W'' l)) ?_
    intro f hfL hf1
    obtain ⟨g, rfl⟩ := (hL f).1 hfL
    obtain ⟨q, hq, hlt⟩ := hC.2.2 g (le_of_eq ((normValuation_map_eq_one_iff hP g).1 hf1))
    refine ⟨hf1.le, ?_⟩
    rw [Charts.GaussExtensionInvariants.mem_algebraicClosureAdjoin_iff]
    by_contra htr
    have hind := (hz.option_iff_transcendental _).2 htr
    let T : Option (Fin C.d) → valuationSubalgebra hw := fun o => Option.elim o ⟨P g, hf1.le⟩ W''
    have e1 : ((aeval T q : valuationSubalgebra hw) : Ω) =
        aeval (fun o => Option.elim o (P g) (fun l => P (C.W l))) q := by
      have h := MvPolynomial.comp_aeval_apply (f := T) (valuationSubalgebra hw).val q
      have e : (fun i => (valuationSubalgebra hw).val (T i)) = fun o => Option.elim o (P g) (fun l => P (C.W l)) := by
        funext o; cases o <;> rfl
      rw [← e]; exact h
    have e2 : ρ (aeval T q) =
        aeval (fun o => Option.elim o (ρ ⟨P g, hf1.le⟩) (fun l => ρ (W'' l))) q := by
      rw [MvPolynomial.comp_aeval_apply]
      congr 2; funext o; cases o <;> rfl
    have h0 : ρ (aeval T q) = 0 := by
      rw [hρ]; show normValuation Ω ((aeval T q : valuationSubalgebra hw) : Ω) < 1
      rw [e1, map_aeval_option_residueCoord, normValuation_map_lt_one_iff hP]; exact hlt
    rw [e2] at h0
    exact hq ((algebraicIndependent_iff.1 hind) q h0)
end Desingularization.SemistableReduction.CubeTranslations.ImageChart
