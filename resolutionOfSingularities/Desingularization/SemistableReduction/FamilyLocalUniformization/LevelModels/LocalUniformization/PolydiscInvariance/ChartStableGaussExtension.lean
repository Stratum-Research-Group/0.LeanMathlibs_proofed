import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.AdmissibleSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DistinguishedCoordinateChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ImageSubalgebra
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.MonomialLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinParametersOfInvariantSetup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussTupleEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem existsChartAfterGaussExtension_of_chartStable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (n : ℕ) {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (hEmb : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields vk Ω) (hBig : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hT : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartStableWithDistinguishedCoordinate vk Ω)
    (h5 : ∀ K₀ : IntermediateField k Ω, Algebra.EssFiniteType k K₀ → Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty K₀)
    (hLevEx : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk)
    (h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PointWithTopRingIsValuation vk) (h2 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IntermediateFieldEssFiniteType (k := k))) (h3 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartOfEmbeddedChart vk) (h4 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbeddedChartCorrespondence vk)
    (h6 : (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartPropertyPassesToGaussExtension (k := k))) (h7 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusInvariantIsGaussAlongCharacters vk) (h8 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SetupProperties vk) (hFO : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartsFullOfBallInvariantValuation vk)
    (hAut : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FamilyRepresentedByIsometricAutomorphism vk) (hHens : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RepresentingAutomorphismPreservesHenselization vk) (hGrp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawPassesToRepresentingAutomorphism vk) (hTor : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RepresentingAutomorphismPreservesTori vk) (hKept : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableChartPreservesFamily vk)
    (hExtE : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricEmbeddingExtendsToGaussExtension vk) (hFamExt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FamilyExtendsToGaussExtension vk) (hTorFam : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily vk) (hRepExt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RepresentsExtendedFamily vk) (hAxOf : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCoordinateShiftOfRegularDirection vk)
    (hAxExt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateShiftExtendsToGaussExtension vk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension vk n := by
  classical
  intro K _ _ j K₀ χ η A R₀ Ps hS hn hFB Ψ hΨ I _ σ l α cap g hax hcap0 hcap1 hg
  obtain ⟨hK, hloc, hMBd, hAR, -, hmin⟩ := h8 K₀ χ η A R₀ Ps hS
  have hEss : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsLocalRingOfFiniteTypeModel R₀ := ⟨A, hS.fg, hS.frac, hS.mem⟩
  obtain ⟨w, hw, hwk⟩ := h1 η hS.val hS.ground
  obtain ⟨P, hP⟩ := hEmb K (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.trdeg_finite_of_essFiniteType hK) w hwk
  have hPi : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P := ⟨hS.val, fun f => by rw [← hw f, ← hP f]; rfl, hS.ground⟩
  have hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)) := hBig.ground
  have hK₀ : Algebra.EssFiniteType k K₀ := h2 hK K₀
  have hK₀m : Algebra.EssFiniteType k (K₀.map P) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (IntermediateField.equivMap K₀ P)).1 hK₀
  obtain ⟨hL, hEL, hK₀', hind, hall, htrL, hAff⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.adjoinParams_properties_of_torusInvariantSetup vk K₀ χ η A R₀ Ps P h2 (h5 _ hK₀m) h6 h7 h8 hS hn hPi hG hDiv
  have hFull := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.isFull_of_isInvariantUnderEtaleBall vk η P _ _ hFO hPi hL hK hFB hG hEL hAff
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.exists_isGaussTuple_one hBig _ htrL (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numParameters Ps)
  obtain ⟨S, b, FF, hSf, hb, hrep, hgrp, htor⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.exists_parameterFamilies_of_torusInvariantSetup K₀ χ η A R₀ Ps P _ a
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numVars_le_numParameters Ps) hAut hHens hGrp hTor h8 hS hEmb hBig hPi hL ha
  obtain ⟨m, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  have hAx : ∀ q : Fin m, ∃ Ax : Desingularization.SemistableReduction.LevelSubrings.CoordinateShift (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))), Ax.cap = cap ∧
      Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageCoordinateShift P (α (eI.symm q)) Ax ∧ ∀ t, 0 < t → (Ax.FixesAtRadius t ↔ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsInvariantUnderPolydisc η (fun _ => t) (α (eI.symm q))) :=
    fun q => hAxOf η P _ (σ (eI.symm q)) (l _) (α _) cap hPi hL (hax _) hcap0 hcap1
  choose Ax hAxc hAxr hAxf using hAx
  have hN : 0 < Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numParameters Ps := by unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numParameters; omega
  obtain ⟨s, u, c, ℓ, C', FF', Tor, hc, hGu, hCD, hCS, hCu, hFF', hTor', hAxC⟩ :=
    hT (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.norm_algebraMap hPi) (K₀.map P) j (fun i => P (χ i)) hK₀' hind hall hFull _ a hN ha _ FF hgrp htor m Ax g hg
      (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hPi A) hAff
      ((Ψ ∪ Finset.univ.image b).image P) (by
        intro ψ hψ
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
        refine ⟨(hL _).2 ⟨f, rfl⟩, (map_ne_zero P).2 ?_⟩
        rcases Finset.mem_union.1 hf with hf | hf
        · exact fun h => hΨ (h ▸ hf)
        · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hf
          exact (hb t).2.1)
  refine ⟨s, fun b => (c b : ℝ), fun x => ℓ (eI x), fun b => ⟨by exact_mod_cast (hc b).1,
    by exact_mod_cast (hc b).2⟩, fun x => ?_, ?_⟩
  · obtain ⟨hcap, hfix, -⟩ := hAxC (eI x)
    have hf := hAxf (eI x)
    simp only [Equiv.symm_apply_apply] at hf
    exact ⟨hcap.trans_eq (hAxc _), fun t ht hnf => hfix t ht fun h => hnf ((hf t ht).1 h)⟩
  intro K' _ _ i v η' hV hGx
  have hcpos : ∀ b, 0 < (c b : ℝ) ∧ (c b : ℝ) ≤ 1 := fun b =>
    ⟨by exact_mod_cast (hc b).1, by exact_mod_cast (hc b).2.le⟩
  have hGuL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))).val u
      (fun b => ((c b : ℝ)).toNNReal) := by
    have : (fun b => ((c b : ℝ)).toNNReal) = c := funext fun b => Real.toNNReal_coe
    rw [this]
    exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le le_sup_left hGu
  obtain ⟨P', hP', hL', hPP', hPu⟩ := hExtE η η' i v (fun b => (c b : ℝ)) P _ u hPi hL hV hGx
    (fun b => (hcpos b).1) hGuL
  have hK' := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.MapBoundedAlgebraicSeries.essFiniteType_of_isPurelyTranscendentalBy i v hV hK
  have hGa' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (K₀.map P) (fun i => P (χ i))) u).val a 1 :=
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_swap ha hGu
  obtain ⟨C0, hC0, hRel⟩ := h3 η' P' _ hP' hL' hK' hG C'
  obtain ⟨-, hSees, hDenI⟩ := h4 η' P' _ C0 C' hP' hL' hC0.2.2.2.2 hRel
  have hAeq : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (P' '' (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) : Set K')) =
      Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hPi A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range u) := by
    have e1 : P' '' (i '' (A : Set K)) = P '' (A : Set K) := by
      rw [Set.image_image]; congr 1; funext f; exact hPP' f
    have e2 : P' '' Set.range v = Set.range u := by
      rw [← Set.range_comp]; congr 1; funext b; exact hPu b
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.adjoin_image_eq_imageSubalgebra hP', Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra_adjoin hP', Set.image_union, e1, e2, Algebra.adjoin_union,
      Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.adjoin_image_eq_imageSubalgebra hPi]
  have hDen0 : C0.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v)) :=
    (hDenI _).2 (by rw [hAeq]; exact hCD)
  have hvR : ∀ b, v b ∈ C0.R := fun b => hDen0.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hR0 : ∀ f ∈ R₀, i f ∈ C0.R := fun f hf =>
    hmin (C0.R.comap (i.restrictScalars vk.integer)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.hasCenter_comap_of_isRestriction hGx.1 C0.cen)
      (fun g hg => hDen0.1 (Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩))) hf
  have hR0' : i '' (R₀ : Set K) ⊆ C0.R := by rintro _ ⟨f, hf, rfl⟩; exact hR0 f hf
  have hSees' : ∀ ψ ∈ Ψ ∪ Finset.univ.image b, C0.IsAdaptedMonomial (i ψ) := fun ψ hψ =>
    (hSees _).2 (by rw [hPP']; exact hCS _ (Finset.mem_image_of_mem P hψ))
  refine ⟨C0, hC0, hDen0, fun ψ hψ => hSees' ψ (Finset.mem_union_left _ hψ),
    fun b => (hSees _).2 (by rw [hPu]; exact hCu b), fun q hq τ' hExt => ?_, fun b τ' hτi hτv => ?_,
    fun x α' hExt => ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hq
    obtain ⟨hid, hTT, hLv, R₀', hloc', hcen', hMBd', -, hfam', -, -, hmin'⟩ := hFamExt η η' i v (fun b => (c b : ℝ)) R₀
      (S t) (Ps.get t) τ' hV hGx hcpos hS.val hloc hEss hS.cen hMBd (hSf t) hExt
    have hrep' := hRepExt η η' i v (fun b => (c b : ℝ)) R₀ (S t) (Ps.get t) τ' P P' _ _ a
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numVars_le_numParameters Ps) t) (FF t).g (FF' t).g hV hGx hcpos hPi hL hP' hL' hPP' hEmb hBig hGa'
      hloc hS.cen hMBd (hSf t) hExt (hrep t) (fun f => (hFF' t).1 (P f) ((hL _).2 ⟨f, rfl⟩))
      (fun b => by rw [hPu]; exact (hFF' t).2.1 b)
    have hDS : C0.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (S t : Set K) ∪ Set.range v)) :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.hasMonomialDenominators_of_monomial_denominator C0 hDen0 (Algebra.adjoin_le (by
          rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
          · exact hR0 f ((hSf t).car.1 hf)
          · exact hvR b))
        (Algebra.subset_adjoin (Or.inl ⟨b t, (hb t).1, rfl⟩))
        (hSees' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))).1
        (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.exists_pow_mul_mem_adjoin_of_pow_mul_mem (hb t).1 (hb t).2.2)
    exact hKept η' P' _ a R₀' _ ⟨(Ps.get t).N, τ', hid, i (Ps.get t).T, (Ps.get t).ε, hTT, hLv⟩
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.parameterEmbedding Ps (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ParameterEmbedding.numVars_le_numParameters Ps) t) (FF' t).g C0 C' hEmb hBig hP' hL' hK' hGa' hloc' hcen' hMBd' hfam'
      (hmin' C0.R C0.cen hR0' hvR) hDS hC0 hRel (FF' t).iso (FF' t).map_param hrep' (hFF' t).2.2
  · obtain ⟨τ₁, hid, hTT, hLv, R₀', -, hloc', hcen', hMBd', -, hfam', -, -, hmin', hKS, hRepT⟩ := hTorFam η η' i v
      (fun b => (c b : ℝ)) R₀ A b τ' hV hGx hcpos hS.val hloc hEss hS.cen hMBd hS.frac hAR (hLevEx hK) hτi hτv
    obtain ⟨ll, hgL, hgu⟩ := (hTor' b).1
    have hrepT := hRepT P' _ a ll (Tor b).g hP' hL' hGa'
      (fun f => by rw [hPP']; exact hgL _ ((hL _).2 ⟨f, rfl⟩)) (fun b' => by simp only [hPu]; exact hgu b')
    have hk := hKept η' P' _ a R₀' _ ⟨1, τ₁, hid, 1, fun _ => true, hTT, hLv⟩
      ⟨fun _ => ll, fun x y _ => Subsingleton.elim x y⟩ (Tor b).g C0 C' hEmb hBig hP' hL' hK' hGa' hloc' hcen'
      hMBd' hfam' (hmin' C0.R C0.cen hR0' hvR) hDen0 hC0 hRel (Tor b).iso (Tor b).map_param hrepT (hTor' b).2
    exact ⟨((hKS C0.R).1).1 hk.1, fun i => ((hKS C0.R).2 _).1 (hk.2.1 i), fun j => ((hKS C0.R).2 _).1 (hk.2.2 j)⟩
  · obtain ⟨-, -, hAx3⟩ := hAxC (eI x)
    have hr := hAxr (eI x)
    simp only [Equiv.symm_apply_apply] at hr
    obtain ⟨τ', hτE, hτc⟩ := hAxExt i v P P' _ _ le_sup_left u (α x) α' (Ax (eI x)) hL hL' hV hPP' hPu hr hExt
    have hmove : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap α' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isDeformationMap_of_isExtensionFixing hV (hax x).1 α' hExt
    obtain ⟨hk1, hk2, hk0, hk3⟩ := hAx3 τ' hτE
    have hk := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.preservesFamily_scaled_and_visible_of_chartRel hRel hP' hL' τ' α' hmove hτc (v (ℓ (eI x))) (u (ℓ (eI x))) (hPu _) hk1 hk2
    refine ⟨hk.1, fun hlt => ?_⟩
    obtain ⟨f, e, he, h | h | h⟩ := hk3 (by rw [hAxc]; exact hlt)
    · exact hk.2 ⟨f, e, he, Or.inl h⟩
    · exact hk.2 ⟨f, e, he, Or.inr h⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isVisible_scaled_of_chartRel_complementCoord hRel hP' hL' τ' α' hmove hτc _ _ (hPu _) hk2 hk0 f e he h

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
