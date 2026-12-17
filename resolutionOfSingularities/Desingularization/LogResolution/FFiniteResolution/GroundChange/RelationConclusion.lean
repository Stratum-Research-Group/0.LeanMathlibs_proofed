import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesByKind
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AdmissibleRadii
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ResidueFieldFiniteOverGauss
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
open Desingularization.LogResolution.PBasisDegree.PDegree Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {v : Valuation K ℝ≥0} {G : AnchorMovingBasis.Ground p K v} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem isPIndependentOverRestrictedValues_of_isPBasisOfOrthonormal [CharP k p] (hIND : IsPBasisOfOrthonormal.{u} p) (T : HullSetting p η n n' j m G) {t : Fin n → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t)
    (F : CoeffFrame T.toGroundSetting) (Δ : FrameDatum F) :
    IsPIndependentOverRestrictedValues p Δ.Fr T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hKc : IsClosed (T.K' : Set P) :=
    (completeSpace_coe_iff_isComplete.mp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph)).isClosed
  have hpb := FrameEvaluation.isPBasis_sum_elim_evalTransitionPoly F Δ ht
  have hxtb : ∀ i, η.toRingHom (T.tb i) ∈ T.K' := fun i => T.B₀_le _ (by
    rw [T.B0_eq]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  let D : DenseModelData p T.K' K :=
    { kst := T.an.kst, e0 := T.an.e0, e'' := T.an.e'', s0 := T.an.s0, ss := T.an.ss,
      pbst := T.an.pbst, fg := T.an.fin, l := T.l, m := Δ.Fr.mτ, tb := T.tb, y := FrameEvaluation.evalTransitionPoly F Δ,
      pb := hpb, s0_tb := T.s0_mem, x := η.toRingHom, x_tb := hxtb, al := T.K'.subtype.comp T.an.al,
      al_mem := fun c => (T.an.al c).2, al_le := T.an.al_le, al_s0 := T.an.al_s0, ρ0 := T.an.ρ0,
      ρ0_lt := T.an.ρ0_lt, al_lnk := T.an.al_lnk }
  have hsub : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤
      (Subfield.closure ((T.K' : Set P) ∪ Set.range D.x)).toSubring :=
    Subring.closure_le.2 fun z hz => Subfield.subset_closure hz
  have hRF : ∀ z ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η), z ∈ D.completedCompositum := fun z hz =>
    subset_closure (hsub hz)
  obtain ⟨w, hwR, hwG⟩ := FrameEvaluation.exists_isGaussVariables_mem_closure T
  have hm : m = Δ.Fr.mτ := by have h1 := Δ.mt_eq; have h2 := T.nK; omega
  obtain ⟨-, huniq⟩ := hIND P T.K' hKc K D Δ.Fr.u Δ.Fr.opb
    ⟨fun i => w (Fin.cast hm.symm i), fun i => ⟨hRF _ (hwR _), hwG.1 _⟩, FrameEvaluation.isGaussVariables_cast T.K' hm w hwG⟩
  have hsub' : Subring.closure (Set.range T.K'.subtype ∪ Set.range (fun l => F.x (Fin.cast Δ.em l))) ≤
      (Subfield.closure ((T.K' : Set P) ∪ Set.range D.x)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨y, rfl⟩ | ⟨l, rfl⟩)
    · exact Subfield.subset_closure (Or.inl y.2)
    · show F.x (Fin.cast Δ.em l) ∈ Subfield.closure ((T.K' : Set P) ∪ Set.range D.x)
      rw [F.x_eq]
      exact Subfield.sum_mem _ fun a _ => Subfield.mul_mem _ (Subfield.subset_closure (Or.inl (F.A_mem _ _)))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  intro c _ hsum I J
  have hmem : ∀ I J, evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (c I J) ∈ D.completedCompositum := fun I J =>
    closure_mono hsub' (evalFrame_mem_closureAdjoinRange _ _ (c I J))
  have hev : ∀ b, evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (Δ.Fr.extraPBasisSeries b)) =
      η (FrameEvaluation.evalTransitionPoly F Δ b) := fun b => FrameEvaluation.evalFrame_eval₂_eq_map_eval₂_generatorValue F Δ (Δ.Fr.Tpol b)
  have h0 := huniq (fun I J => evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (c I J)) hmem (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [hev]
    rfl)
  exact congrFun (congrFun h0 I) J

end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem relationConclusionAtFlatLevels [CharP k p] : RelationConclusionAtFlatLevels.{u} p k := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hk F Δ hW
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  exact AnchorMovingBasis.embeddingPairsAgreeOnRelationCoeffs_of_anchorsEq p (AnchorMovingBasis.anchorsEqOfClosePIndepValues p) (datumWithGroundTies Y.l_eq hk Δ).Fr Y.T.K'.subtype
    (fun l => (frameWithGroundTies Y.l_eq hk F).x (Fin.cast (datumWithGroundTies Y.l_eq hk Δ).em l)) (AnchorMovingBasis.sphericallyComplete_top Y.T.sph) (fun _ => rfl)
    (AnchorMovingBasis.FrameEvaluation.isFrameValues_values (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ))
    (isPIndependentOverRestrictedValues_of_isPBasisOfOrthonormal (k := k) (AnchorMovingBasis.isPBasisOfOrthonormal p) (fullSettingWithGroundTies Y.T Y.l_eq hk) hFr.sep (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ))
    (fun i => AnchorMovingBasis.FrameEvaluation.evalFrame_relationsAtZero (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ) i)
    (fun G' hG' => ⟨(datumWithGroundTies Y.l_eq hk Δ).normal G' hG',
      AnchorMovingBasis.FrameEvaluation.evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ) G'⟩)

theorem relationConclusionAtLevelsOfKind [CharP k p] (κ : Desingularization.LogResolution.DeckTransformations.QuotientKind) : RelationConclusionAtLevelsOfKind.{u} p k κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hk F Δ
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CompleteSpace Y.T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph
  exact AnchorMovingBasis.embeddingPairsAgreeOnRelationCoeffs_of_anchorsEq p (AnchorMovingBasis.anchorsEqOfClosePIndepValues p) (datumWithGroundTies Y.l_eq hk Δ).Fr Y.T.K'.subtype
    (fun l => (frameWithGroundTies Y.l_eq hk F).x (Fin.cast (datumWithGroundTies Y.l_eq hk Δ).em l)) (AnchorMovingBasis.sphericallyComplete_top Y.T.sph) (fun _ => rfl)
    (AnchorMovingBasis.FrameEvaluation.isFrameValues_values (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ))
    (isPIndependentOverRestrictedValues_of_isPBasisOfOrthonormal (k := k) (AnchorMovingBasis.isPBasisOfOrthonormal p) (fullSettingWithGroundTies Y.T Y.l_eq hk) hFr.sep (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ))
    (fun i => AnchorMovingBasis.FrameEvaluation.evalFrame_relationsAtZero (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ) i)
    (fun G' hG' => ⟨(datumWithGroundTies Y.l_eq hk Δ).normal G' hG',
      AnchorMovingBasis.FrameEvaluation.evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ) G'⟩)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
