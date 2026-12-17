import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowCoefficient
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FlowParameterNorm
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TaylorCoeffUniformBoundDefs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationRigidity
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WoundCompleteTargetsWindow
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesByKind
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinates
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesExistence
import Desingularization.LogResolution.OrthonormalPBasis.OrthonormalPBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.InfiniteFiberPartners
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ExtensionOfMargin
import Desingularization.LogResolution.ContractionFlows.StartAnchor
import Desingularization.LogResolution.SphericallyCompleteFields.OrthonormalPBasisReindex
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CollapseVariables
import Desingularization.LogResolution.FFiniteResolution.GroundChange.LeadingUnitIndex
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.LogResolution.ContractionFlows.FiberSystemRenaming
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.IsometricExtensions.CoefficientMapSubst
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.UniformizationStates.TangentModels
import Desingularization.CompleteValuedFields.SupNormMul
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameDatum
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PivotBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CoeffNormBounded
import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower
import Desingularization.LogResolution.OrthonormalPBasis.GenericUnitriangular
import Desingularization.LogResolution.OrthonormalPBasis.ScaledUltralimit
import Desingularization.LogResolution.UniformizationStates.TriangularFrames
import Desingularization.OrthogonalPBasis.AsymptoticConeField
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
import Desingularization.OrthogonalPBasis.TaylorMap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundTies
import Desingularization.LogResolution.ContractionFlows.VisibleFlows
import Desingularization.LogResolution.ContractionFlows.CoefficientMap
import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
import Desingularization.LogResolution.IsometricExtensions.GaussNorm
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.ContractionFlows.CompositumSubfield
import Desingularization.LogResolution.SphericallyCompleteFields.NormedResidueField
import Desingularization.LogResolution.UniformizationStates.ValuedPBasisFrames
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
import Desingularization.LogResolution.IsometricExtensions.FormalInverseOrder
import Desingularization.CompleteValuedFields.BoundedCoeffs
import Desingularization.LogResolution.IsometricExtensions.TaylorRingHomConstruction
import Desingularization.LogResolution.IsometricExtensions.DisplacedTaylorRingHom
import Desingularization.LogResolution.ContractionFlows.TaylorSubstitution
import Desingularization.LogResolution.ContractionFlows.OrthonormalPBasisMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace GaussExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem Desingularization.LogResolution.FiberSystems.GaussNorm

structure GaussExtensionData (p : ℕ) (Kb : Type u) [NormedField Kb] {kst : Type u} [Field kst] {e0 e'' : ℕ} (s0 : Fin e0 → kst)
    (ss : Fin e'' → kst) (al : kst →+* Kb) (Kh : Subfield Kb) (ρ' : ℝ) where
  KbP : Type u
  [instNormedFieldExtField : NormedField KbP]
  [umP : IsUltrametricDist KbP]
  [csP : CompleteSpace KbP]
  emb : Kb →+* KbP
  emb_iso : ∀ x, ‖emb x‖ = ‖x‖
  Y : Fin e'' → KbP
  gauss_ge : ∀ (F : MvPolynomial (Fin e'') Kb) I, ‖F.coeff I‖ * ρ' ^ I.degree ≤ ‖MvPolynomial.eval₂ emb Y F‖
  gauss_le : ∀ (F : MvPolynomial (Fin e'') Kb) (c : ℝ), (∀ I, ‖F.coeff I‖ * ρ' ^ I.degree ≤ c) →
    ‖MvPolynomial.eval₂ emb Y F‖ ≤ c
  dense : ∀ (x : KbP) (ε : ℝ), 0 < ε → ∃ F F' : MvPolynomial (Fin e'') Kb,
    ‖x - MvPolynomial.eval₂ emb Y F / MvPolynomial.eval₂ emb Y F'‖ < ε
  alP : kst →+* KbP
  alP_ss : ∀ b, alP (ss b) = emb (al (ss b)) + Y b
  alP_s0 : ∀ i, alP (s0 i) = emb (al (s0 i))
  alP_le : ∀ c, ‖alP c - emb (al c)‖ ≤ ρ'
  EP : Subfield KbP
  EP_eq : (EP : Set KbP) = closure (Subfield.closure ((emb '' (Kh : Set Kb)) ∪ Set.range alP) : Set KbP)
attribute [instance] GaussExtensionData.instNormedFieldExtField GaussExtensionData.umP GaussExtensionData.csP

theorem nonempty_gaussExtensionData {p : ℕ} [Fact p.Prime] (Kb : Type u) [NormedField Kb] [IsUltrametricDist Kb] [CharP Kb p]
    {kst : Type u} [Field kst] {e0 e'' : ℕ} (s0 : Fin e0 → kst) (ss : Fin e'' → kst)
    (pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)) (al : kst →+* Kb) (al_le : ∀ c, ‖al c‖ ≤ 1) (Kh : Subfield Kb)
    (ρ' : ℝ) (h0 : 0 < ρ') (h1 : ρ' < 1) : Nonempty (GaussExtensionData p Kb s0 ss al Kh ρ') := by
  classical
  have : CharP kst p := (RingHom.charP_iff_charP al p).2 inferInstance
  obtain ⟨T, ⟨hTt, hTc⟩, -⟩ :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p kst (Sum.elim s0 ss) ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p _).1 pb)
  set lN : ℝ≥0 := ⟨ρ', h0.le⟩ with hlN_def
  have hlN : 0 < lN := h0
  obtain ⟨H, iH, uH, cH, aH, f1, hf1⟩ := existsIsometricCompleteAlgClosed.{u} (normedFractionField (gaussValuation (j := e'') (S := Kb) lN hlN))
  set Ψ : MvPolynomial (Fin e'') Kb →+* H := f1.comp (toNormedFractionField (gaussValuation (j := e'') (S := Kb) lN hlN)) with hΨ_def
  have hΨ : ∀ F, ‖Ψ F‖ = (Desingularization.LogResolution.FiberSystems.GaussNorm.gaussNorm lN F : ℝ) := fun F => by
    simp only [Ψ, RingHom.comp_apply, hf1, norm_toNormedFractionField]; rfl
  set Lf : Subfield H := f1.fieldRange with hLf
  set K : Subfield H := Lf.topologicalClosure with hK
  have : CompleteSpace K := (Subfield.isClosed_topologicalClosure Lf).completeSpace_coe
  have hmem : ∀ F, Ψ F ∈ K := fun F => Subfield.le_topologicalClosure Lf (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
  let emb : Kb →+* K := (Ψ.comp MvPolynomial.C).codRestrict K (fun x => hmem _)
  let Y : Fin e'' → K := fun b => ⟨Ψ (MvPolynomial.X b), hmem _⟩
  have hev : ∀ F, ((MvPolynomial.eval₂ emb Y F : K) : H) = Ψ F := by
    intro F
    have h1 := MvPolynomial.eval₂_comp_left K.subtype emb Y F
    simp only [Subfield.coe_subtype] at h1
    rw [h1]
    have h2 : Ψ = MvPolynomial.eval₂Hom (K.subtype.comp emb) (K.subtype ∘ Y) := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [emb]
      · intro m; simp [Y]
    rw [h2]; rfl
  have hnev : ∀ F, ‖MvPolynomial.eval₂ emb Y F‖ = (Desingularization.LogResolution.FiberSystems.GaussNorm.gaussNorm lN F : ℝ) := fun F => by
    rw [← hΨ F, ← hev F]; rfl
  have hY : ∀ b, ‖Y b‖ = ρ' := fun b => by
    change ‖Ψ (MvPolynomial.X b)‖ = ρ'
    rw [hΨ, gaussNorm_X]; rfl
  have hembn : ∀ x, ‖emb x‖ = ‖x‖ := fun x => by
    change ‖Ψ (MvPolynomial.C x)‖ = ‖x‖
    rw [hΨ, gaussNorm_C]; rfl
  let _ : LinearOrder (Fin e0 ⊕ Fin e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  let Y' : Fin e0 ⊕ Fin e'' → K := Sum.elim 0 Y
  have hY'le : ∀ m, ‖Y' m‖ ≤ ρ' := by
    intro m; cases m with
    | inl i => simp [Y', h0.le]
    | inr b => simp [Y', hY]
  have hY'lt : ∀ m, ‖Y' m‖ < 1 := fun m => (hY'le m).trans_lt h1
  let g : kst →+* K := emb.comp al
  have hg : ∀ c, ‖g c‖ ≤ 1 := fun c => by
    change ‖emb (al c)‖ ≤ 1
    rw [hembn]; exact al_le c
  let Φ : kst →+* MvPowerSeries (Fin e0 ⊕ Fin e'') K := (MvPowerSeries.map g).comp T
  have hΦc : ∀ c I, ‖coeff I (Φ c)‖ ≤ 1 := fun c I => by
    simp only [Φ, RingHom.comp_apply, MvPowerSeries.coeff_map]; exact hg _
  have hbdd : ∀ c, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ c) := fun c => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (hΦc c)
  let Φ' : kst →+* boundedSubring (Fin e0 ⊕ Fin e'') K := Φ.codRestrict _ hbdd
  let alP : kst →+* K := (evalRingHomBounded hY'lt).comp Φ'
  have halP : ∀ c, alP c = Desingularization.NonarchimedeanAnalysis.evalTsum Y' (Φ c) := fun c => rfl
  have hΦt : ∀ i, Φ (Sum.elim s0 ss i) = C (g (Sum.elim s0 ss i)) + X i := fun i => by
    simp only [Φ, RingHom.comp_apply, hTt i, map_add, MvPowerSeries.map_X, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.map_C]
  refine ⟨{
    KbP := K
    emb := emb
    emb_iso := hembn
    Y := Y
    gauss_ge := ?_
    gauss_le := ?_
    dense := ?_
    alP := alP
    alP_ss := ?_
    alP_s0 := ?_
    alP_le := ?_
    EP := (Subfield.closure ((emb '' (Kh : Set Kb)) ∪ Set.range alP)).topologicalClosure
    EP_eq := rfl }⟩
  · intro F I
    rw [hnev]
    have := weightedCoeffNorm_le_gaussNorm lN F I
    have h2 := NNReal.coe_le_coe.2 this
    have hlc : (lN : ℝ) = ρ' := rfl
    simpa [Desingularization.LogResolution.FiberSystems.GaussNorm.weightedCoeffNorm, hlc] using h2
  · intro F c hc
    have hc0 : 0 ≤ c := le_trans (by positivity) (hc 0)
    rw [hnev]
    have hlc : (lN : ℝ) = ρ' := rfl
    have := gaussNorm_le_of_forall_weightedCoeffNorm_le lN F ⟨c, hc0⟩ (fun I => by
      apply NNReal.coe_le_coe.1
      change ((Desingularization.LogResolution.FiberSystems.GaussNorm.weightedCoeffNorm lN F I : ℝ)) ≤ c
      simpa [Desingularization.LogResolution.FiberSystems.GaussNorm.weightedCoeffNorm, hlc] using hc I)
    exact_mod_cast this
  · intro x ε hε
    have hx : (x : H) ∈ closure (Lf : Set H) := x.2
    obtain ⟨y, hyL, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨q, rfl⟩ := RingHom.mem_fieldRange.1 hyL
    obtain ⟨a, b, rfl⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.exists_eq_div_toNormedFractionField _ q
    refine ⟨a, b, ?_⟩
    have e1 : ((MvPolynomial.eval₂ emb Y a / MvPolynomial.eval₂ emb Y b : K) : H) = Ψ a / Ψ b := by
      rw [Subfield.coe_div, hev, hev]
    change ‖((x - MvPolynomial.eval₂ emb Y a / MvPolynomial.eval₂ emb Y b : K) : H)‖ < ε
    rw [Subfield.coe_sub, e1]
    rw [dist_eq_norm, map_div₀] at hxy
    exact hxy
  · intro b
    rw [halP]
    have := hΦt (Sum.inr b)
    simp only [Sum.elim_inr] at this
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hY'lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  · intro i
    rw [halP]
    have := hΦt (Sum.inl i)
    simp only [Sum.elim_inl] at this
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hY'lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    simp [Y', g]
  · intro c
    rw [halP]
    have h := norm_evalTsum_sub_constantCoeff_le h0.le h1.le hY'le hY'lt (hbdd c) zero_le_one (fun I _ => hΦc c I)
    have hcc : constantCoeff (Φ c) = emb (al c) := by
      simp only [Φ, RingHom.comp_apply, MvPowerSeries.constantCoeff_map, hTc]; rfl
    rw [hcc, one_mul] at h
    exact h

end GaussExtension

section
open Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.GaussExtension Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem flowMovingBasisUniformlyBounded_of_existsIsometricTaylorShift [CharP k p] (hTaylorCoeffUniformBound : TaylorCoeffUniformBound.{u}) (hXi : ExistsIsometricTaylorShift k p) (hLF : Desingularization.LogResolution.ArtinSchreierFlows.ExistsGoodFiberSystem k p)
    (hSg : NormCoeffFlowAtAnchorLtOne k p) (hSt : Desingularization.LogResolution.ArtinSchreierFlows.ExistsTaylorChart k p) (hRel : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusionAtFlatLevels p k) :
    FlowMovingBasisUniformlyBounded k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hs he hkap F Δ hO hW W hB b
  obtain ⟨Z⟩ := hSt K P v G η n t s e' j hj hη hF hsj Y hs he hkap W
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.T.K' p := Y.T.K'.subtype.charP Subtype.val_injective p
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  have : CharP Z.Kb p := Z.Kb.subtype.charP Subtype.val_injective p
  have : CharP Y.T.an.kst p := Y.T.an.kst.subtype.charP Subtype.val_injective p
  have : CompleteSpace Z.E.Q := Desingularization.LogResolution.FiberSystems.TranslationComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  have : CompleteSpace Z.Kb := Z.Kb_closed.completeSpace_coe
  have : CompleteSpace Y.T.K' := Desingularization.LogResolution.FiberSystems.TranslationComposition.completeSpace_of_sphericallyComplete Y.T.sph
  haveI : IsAlgClosed Z.E.Q := Z.E.big.ac
  obtain ⟨i₀, hi₀⟩ := hB
  have hs0 : ∀ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj ∨ (Y.T.an.s0 i : K) ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t j := by
    intro i
    obtain ⟨i', hi'⟩ := Y.T.s0_mem i
    rw [hi', Y.tb_eq i']
    by_cases hl : ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) = j
    · left
      have : Fin.cast Y.l_eq i' = Fin.last j := Fin.ext hl
      rw [this]
      rfl
    · right
      have h2 := (Fin.cast Y.l_eq i').2
      exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj (Fin.cast Y.l_eq i'), by
        show ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) < j; omega, rfl⟩
  have hs0B : ∀ i, i ≠ i₀ → (Y.T.an.s0 i : K) ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t j := by
    intro i hi
    rcases hs0 i with h | h
    · exfalso; apply hi
      have := PositiveCoeffNormBound.injective_of_isPBasis Y.T.an.pbst (a₁ := Sum.inl i) (a₂ := Sum.inl i₀)
        (Subtype.ext (h.trans hi₀.symm))
      exact Sum.inl_injective this
    · exact h
  have hρ0 : 0 ≤ Y.T.an.ρ := (norm_nonneg _).trans (Y.T.an.al_ss b)
  set ρ' : ℝ := (Y.T.an.ρ + 1) / 2 with hρ'
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  have hρ'1 : ρ' < 1 := by rw [hρ']; linarith [Y.T.an.ρ_lt]
  have hρρ' : Y.T.an.ρ < ρ' := by rw [hρ']; linarith [Y.T.an.ρ_lt]
  let al' : Y.T.an.kst →+* Z.Kb := (embeddingHom Z).comp Y.T.an.al
  have hal' : ∀ c, ‖al' c‖ ≤ 1 := fun c => by
    show ‖embeddingHom Z (Y.T.an.al c)‖ ≤ 1
    rw [norm_embeddingHom]; exact Y.T.an.al_le c
  obtain ⟨D⟩ := nonempty_gaussExtensionData (p := p) Z.Kb Y.T.an.s0 Y.T.an.ss Y.T.an.pbst al' hal' (coeffFieldAdjoinClosure Z) ρ' hρ'0 hρ'1
  obtain ⟨tk, htk_c, htk_ss, htk_s0⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint.exists_taylorHom_of_isPBasis (p := p) Y.T.an.s0 Y.T.an.ss Y.T.an.pbst
  let P0' : Subfield Y.T.K' := Y.T.P₀.comap Y.T.K'.subtype
  let Pf : Subfield Z.Kb := P0'.map (kappaHom Z)
  have hPf : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → embeddingHom Z x ∈ Pf := fun x hx => by
    rw [embeddingHom_eq_kappaHom_of_mem_perfectSubfield Z x hx]; exact ⟨x, hx, rfl⟩
  have hPf_le : Pf ≤ coeffFieldAdjoinClosure Z := by
    rintro _ ⟨x, -, rfl⟩; exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z x)
  have hPf_onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Pf, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := Y.T.P₀_onto r hr
    exact ⟨embeddingHom Z ⟨x, Y.T.le₁ hx⟩, hPf _ hx, by rw [norm_embeddingHom]; exact hxr⟩
  obtain ⟨π', hπ'P, hπ'n⟩ := hPf_onto ρ' hρ'0.le
  have hE_s0 : ∀ i, al' (Y.T.an.s0 i) ∈ coeffFieldAdjoinClosure Z := by
    intro i
    have hB : (Y.T.an.s0 i : K) ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t (j + 1) := by
      obtain ⟨i', hi'⟩ := Y.T.s0_mem i
      rw [hi', Y.tb_eq i']
      exact mem_baseSubfield_of_lt _ (by simpa using (Fin.cast Y.l_eq i').2)
    have e : Y.T.an.al (Y.T.an.s0 i) = ⟨η (Y.T.an.s0 i), eta_mem_coeffField_of_mem_baseSubfield hB⟩ := Subtype.ext (Y.T.an.al_s0 i)
    show embeddingHom Z (Y.T.an.al (Y.T.an.s0 i)) ∈ coeffFieldAdjoinClosure Z
    rw [e]; exact embeddingHom_mem_coeffFieldAdjoinClosure_of_mem_baseSubfield Z hB
  let V : VisibilityData.{u} p :=
    { Kb := Z.Kb
      kst := Y.T.an.kst
      e0 := Y.T.an.e0
      e'' := Y.T.an.e''
      s0 := Y.T.an.s0
      ss := Y.T.an.ss
      pb := Y.T.an.pbst
      tk := tk
      tk_c := htk_c
      tk_ss := htk_ss
      tk_s0 := htk_s0
      al := al'
      al_le := hal'
      ρ' := ρ'
      π' := π'
      π'_norm := hπ'n
      ρ'_pos := hρ'0
      ρ'_lt := hρ'1
      KbP := D.KbP
      emb := D.emb
      emb_iso := D.emb_iso
      Y := D.Y
      gauss_ge := D.gauss_ge
      gauss_le := D.gauss_le
      dense := D.dense
      alP := D.alP
      alP_ss := D.alP_ss
      alP_s0 := D.alP_s0
      alP_le := D.alP_le
      E := coeffFieldAdjoinClosure Z
      E_closed := Subfield.isClosed_topologicalClosure _
      E_s0 := hE_s0
      Pf := Pf
      Pf_le := hPf_le
      Pf_onto := hPf_onto
      EP := D.EP
      EP_eq := D.EP_eq }
  let F' : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p Y.T.K' Y.T.an.kst := { Δ.Fr with j := j + 1, u := Y.T.u, opb := Y.T.opb }
  let φ : Y.T.K' →+* coeffFieldImage Z :=
    { toFun := fun x => ⟨kappaHom Z x, kappaHom_mem_coeffFieldImage Z x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hφs : Function.Surjective φ := by
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := fun x => norm_kappaHom Z x
  have hP : ∀ x ∈ F'.P, embeddingHom Z x ∈ coeffFieldAdjoinClosure Z := fun x hx => by
    rw [embeddingHom_eq_kappaHom_of_mem_perfectSubfield Z x ((Δ.P_eq x).1 hx)]; exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z x)
  have hopb1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a => φ (Y.T.u a)) := isOrthonormalPBasis_map_of_isometry φ hφs hφn Y.T.u Y.T.opb
  have hopb2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) fun _ : Fin 1 => startCoordinate Z) := by
    have : Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) (fun _ : Fin 1 => startCoordinate Z) = Z.us := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.us_eq.1 a).symm
      · rw [Fin.fin_one_eq_zero a]; rfl
    rw [this]; exact Z.opb_s
  have hopb3 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => embeddingHom Z (F'.u a)) fun _ : Fin 1 => startCoordinate Z) := by
    have : Sum.elim (fun a => embeddingHom Z (F'.u a)) (fun _ : Fin 1 => startCoordinate Z) = Z.ue := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.ue_eq.1 a).symm
      · exact Subtype.ext (by rw [Sum.elim_inr, coe_startCoordinate, Z.ue_eq.2])
    rw [this]; exact Z.opb_e
  have hON' : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T' : Y.T.K' →+* H),
      (∀ y, ‖T' y‖ = ‖y‖) → F'.PreservesResidueOrthonormality T' := fun H _ _ _ T' hT' =>
    preservesResidueOrthonormalityIntoComplete p Y.T.K' Y.T.an.kst F' (sphericallyComplete_top Y.T.sph) H T' hT'
  let zc : Fin (j + 1) ⊕ Fin 1 → coeffFieldAdjoinClosure Z := fun i =>
    ⟨Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) (fun _ : Fin 1 => startCoordinate Z) i, by
      rcases i with a | a
      · exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (φ (Y.T.u a)).2
      · exact startCoordinate_mem_coeffFieldAdjoinClosure Z⟩
  have hzc : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zc := ((Desingularization.LogResolution.AdditivePolynomials.orthonormalPBasis_properties (p := p)).2.2.1 Z.Kb (coeffFieldImage Z) (coeffFieldAdjoinClosure Z) (j + 1) 1
    (fun a => φ (Y.T.u a)) (fun _ => startCoordinate Z) zc hopb1 hopb2 rfl (fun i => rfl)).1
  let z : Fin (j + 1 + 1) → coeffFieldAdjoinClosure Z := zc ∘ finSumFinEquiv.symm
  have hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z := Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis.isOrthonormalPBasis_comp_equiv_symm p finSumFinEquiv zc hzc
  have hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => ((z i : coeffFieldAdjoinClosure Z) : Z.Kb)) :=
    Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis.isOrthonormalPBasis_comp_equiv_symm p finSumFinEquiv _ hopb2
  obtain ⟨ze, hze, hrow⟩ := existsSmallFrameCoordsAtFlatLevels k p K P v G η n t s e' j hj hη hF hsj Y hs he hkap F Δ hW
  have hRel' := hRel K P v G η n t s e' j hj hη hF hsj Y hs he hkap F Δ hW
  have hWin := movingWindowOfIsWoundCompleteTargets p Y.T.K' Y.T.an.kst (groundFrameToFrameData F') Δ.Ibar_eq hON' hW 1
  obtain ⟨K1P, hHyp⟩ := visibilityHypAtMarginOfFrame (p := p) Y.T.K' V (groundFrameToFrameData F') (embeddingHom Z) Δ.e0_eq.symm Δ.e''_eq.symm
    (j + 1 + 1) 1 z (fun _ => startCoordinate Z) ze (fun i => (Δ.s0_eq i).symm) (fun i => (Δ.ss_eq i).symm)
    (fun c => by show embeddingHom Z (Y.T.an.al c) = embeddingHom Z (Δ.Fr.al c); rw [Δ.al_eq]) Δ.Ibar_eq hW hWin hON' hRel'
    (norm_embeddingHom Z) hP (fun i => embeddingHom_tGeneratorCoeff_mem_coeffFieldAdjoinClosure Z F Δ i) hz hz' hopb3 hze hrow
    (by show 0 ≤ Δ.Fr.ρ; rw [Δ.rho_eq]; exact hρ0) (by show Δ.Fr.ρ < ρ'; rw [Δ.rho_eq]; exact hρρ')
  obtain ⟨xd, hxd1, hxd2, hxd3, hxd4, hxd5⟩ :=
    hXi K P v G η n t s e' j hj hη hF hsj Y hs he hkap W Z Z.E.Q (RingHom.id _) (fun _ => rfl)
  let E₀ : Subring Z.Kb := Subring.closure (Set.range (kappaHom Z) ∪ {startCoordinate Z})
  have hPfE₀ : ∀ x ∈ V.Pf, x ∈ E₀ := by
    rintro _ ⟨y, -, rfl⟩; exact Subring.subset_closure (Or.inl ⟨y, rfl⟩)
  have hE₀E : ∀ x ∈ E₀, x ∈ V.E := by
    intro x hx
    refine (Subring.closure_le (t := (coeffFieldAdjoinClosure Z).toSubring)).2 ?_ hx
    rintro _ (⟨y, rfl⟩ | h)
    · exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z y)
    · rw [Set.mem_singleton_iff.1 h]; exact startCoordinate_mem_coeffFieldAdjoinClosure Z
  have hdense : ∀ x ∈ V.E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ E₀, ∃ b ∈ E₀, b ≠ 0 ∧ ‖x - a / b‖ < ε := by
    intro x hx ε hε
    have hx' : x ∈ closure ((coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => startCoordinate Z) : Subfield Z.Kb) :
        Set Z.Kb) := hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ε hε
    have hle : coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => startCoordinate Z) ≤
        Subfield.closure (Set.range (kappaHom Z) ∪ {startCoordinate Z}) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨w, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
      · rw [Subfield.closure_le]
        rintro _ ⟨_, rfl⟩; exact Subfield.subset_closure (Or.inr rfl)
    obtain ⟨a, ha, c, hc, hac⟩ := Subfield.mem_closure_iff.1 (hle hy)
    by_cases hc0 : c = 0
    · refine ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, ?_⟩
      have hy0 : y = 0 := by rw [← hac, hc0, div_zero]
      rw [zero_div]; rw [hy0, dist_eq_norm] at hxy; exact hxy
    · exact ⟨a, ha, c, hc, hc0, by rw [hac, ← dist_eq_norm]; exact hxy⟩
  have hpoly : ∀ a ∈ E₀, ∃ A : Polynomial Z.E.Q, ∀ δ, xd δ a = A.eval (δ : Z.E.Q) := by
    intro a ha
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | hx
      · exact ⟨Polynomial.C (Z.κ y), fun δ => by rw [hxd3 δ (kappaHom Z y) y rfl, Polynomial.eval_C]; rfl⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨Polynomial.C (Z.b₀ : Z.E.Q) + Polynomial.X, fun δ => by
          rw [hxd4 δ (startCoordinate Z) (coe_startCoordinate Z), Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, coe_startCoordinate]; rfl⟩
    | zero => exact ⟨0, fun δ => by simp⟩
    | one => exact ⟨1, fun δ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA⟩ := hx; obtain ⟨B, hB⟩ := hy
      exact ⟨A + B, fun δ => by rw [map_add, hA, hB, Polynomial.eval_add]⟩
    | neg x _ hx =>
      obtain ⟨A, hA⟩ := hx
      exact ⟨-A, fun δ => by rw [map_neg, hA, Polynomial.eval_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨A, hA⟩ := hx; obtain ⟨B, hB⟩ := hy
      exact ⟨A * B, fun δ => by rw [map_mul, hA, hB, Polynomial.eval_mul]⟩
  have hs0fix : ∀ (δ : {δ : Z.E.Q // ‖δ‖ < 1}) i, i ≠ i₀ →
      xd δ (V.al (V.s0 i)) = Z.Kb.subtype (V.al (V.s0 i)) := by
    intro δ i hi
    set g := Y.T.an.al (Y.T.an.s0 i) with hg
    have hfix : W.ψ g = PowerSeries.C g := W.apply_eq_C_of_base g _ (hs0B i hi) (Y.T.an.al_s0 i)
    have hh := hxd5 δ g (embeddingHom Z g) rfl
    have hf : (fun m : ℕ => (RingHom.id Z.E.Q) (Z.E.i ((PowerSeries.coeff m (W.ψ g) : Y.T.K') : P)) *
        (δ : Z.E.Q) ^ m) = fun m => if m = 0 then Z.E.i (g : P) else 0 := by
      funext m
      rw [hfix]
      rcases m with _ | m
      · simp
      · simp [PowerSeries.coeff_C]
    rw [hf] at hh
    exact (hh.unique (hasSum_ite_eq 0 _)).trans rfl
  have hlam : ‖Z.E.i ((W.lam : Y.T.K') : P)‖ < 1 := by
    rw [Z.E.iso]
    exact normFlowParamLtOne_of_existsGoodFiberSystem k p hLF K P v G η n t s e' j hj hη hF hsj Y hs he hkap W ⟨i₀, hi₀⟩
  have hs0mv : ∀ (δ : {δ : Z.E.Q // ‖δ‖ < 1}), xd δ (V.al (V.s0 i₀)) =
      Z.Kb.subtype (V.al (V.s0 i₀)) + Z.E.i ((W.lam : Y.T.K') : P) * (δ : Z.E.Q) := by
    intro δ
    set g := Y.T.an.al (Y.T.an.s0 i₀) with hg
    have hmv : W.ψ g = PowerSeries.C g + PowerSeries.C W.lam * PowerSeries.X :=
      W.mv g (by rw [Y.T.an.al_s0 i₀]; exact congrArg η hi₀)
    have hh := hxd5 δ g (embeddingHom Z g) rfl
    set fs : ℕ → Z.E.Q := fun m => (RingHom.id Z.E.Q) (Z.E.i ((PowerSeries.coeff m (W.ψ g) : Y.T.K') : P)) *
        (δ : Z.E.Q) ^ m with hfs
    have h2 : HasSum fs (∑ m ∈ Finset.range 2, fs m) := hasSum_sum_of_ne_finset_zero (fun m hm => by
          simp only [Finset.mem_range, not_lt] at hm
          simp only [hfs]
          rw [hmv]
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
          simp [PowerSeries.coeff_C, PowerSeries.coeff_X])
    show xd δ (embeddingHom Z g) = ((embeddingHom Z g : Z.Kb) : Z.E.Q) + _
    rw [hh.unique h2, Finset.sum_range_succ, Finset.sum_range_one, hfs, hmv]
    simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
  let c : Fin V.e'' → ℕ → Z.E.Q := fun b m =>
    if m = 0 then 0 else Z.E.i ((PowerSeries.coeff m (W.ψ (Y.T.an.al (Y.T.an.ss b))) : Y.T.K') : P)
  have hc : ∀ b m, ‖c b m‖ < 1 := by
    intro b m
    by_cases hm : m = 0
    · simp [c, hm]
    · simp only [c, if_neg hm]
      rw [Z.E.iso]
      exact hSg K P v G η n t s e' j hj hη hF hsj Y hs he hkap W ⟨i₀, hi₀⟩ b m (Nat.pos_of_ne_zero hm)
  have hss : ∀ (δ : {δ : Z.E.Q // ‖δ‖ < 1}) b, xd δ (V.al (V.ss b)) =
      Z.Kb.subtype (V.al (V.ss b)) + ∑' m : ℕ, c b (m + 1) * (δ : Z.E.Q) ^ (m + 1) := by
    intro δ b
    set g := Y.T.an.al (Y.T.an.ss b) with hg
    have hh := hxd5 δ g (embeddingHom Z g) rfl
    show xd δ (embeddingHom Z g) = ((embeddingHom Z g : Z.Kb) : Z.E.Q) + _
    rw [← hh.tsum_eq, hh.summable.tsum_eq_zero_add]
    congr 1
    · simp [W.const g]
  obtain ⟨r, hr1, hr⟩ := hTaylorCoeffUniformBound p V inferInstance K1P _ hHyp E₀ hPfE₀ hE₀E hdense i₀ Z.E.Q Z.Kb.subtype
    (fun _ => rfl) (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (by rintro _ ⟨x, rfl⟩; exact Z.Kb_le x.2))
      Z.small.1) Z.small.2 Z.E.big.onto _ hlam xd (fun δ x => hxd1 δ x) (fun δ x => hxd2 δ x) hpoly hs0fix
    hs0mv c hc hss b
  refine ⟨r, hr1, fun m hm => ?_⟩
  have := hr m hm
  simp only [c, if_neg hm.ne'] at this
  rwa [Z.E.iso] at this

theorem flowMovingBasisUniformlyBounded_of_existsNormalFormPBasis [Desingularization.PerfectBaseField k] [CharP k p] (hTaylorCoeffUniformBound : TaylorCoeffUniformBound.{u}) (hLF : Desingularization.LogResolution.ArtinSchreierFlows.ExistsGoodFiberSystem k p)
    (hSt : Desingularization.LogResolution.ArtinSchreierFlows.ExistsTaylorChart k p) (hLS : Desingularization.LogResolution.ArtinSchreierFlows.ExistsLiftOfCentred k p) (hPB : Desingularization.LogResolution.ArtinSchreierFlows.ExistsNormalFormPBasis k p)
    (hRel : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusionAtFlatLevels p k) : FlowMovingBasisUniformlyBounded k p :=
  flowMovingBasisUniformlyBounded_of_existsIsometricTaylorShift k p hTaylorCoeffUniformBound existsIsometricTaylorShift hLF (normCoeffFlowAtAnchorLtOne_of_existsGoodFiberSystem k p hLF hSt hLS hPB) hSt hRel

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
