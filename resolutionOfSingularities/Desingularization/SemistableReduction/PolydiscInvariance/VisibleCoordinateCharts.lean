import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ScaledDeformation
import Desingularization.SemistableReduction.PolydiscInvariance.PureTranscendentalGaussTuple
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
import Desingularization.SemistableReduction.EquivariantFamilies.ThetaActions
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable (k : Type u) [Field k]

theorem visibleCoordinateChartsOnGaussExtension_of_existsHahnEmbedding [Desingularization.PerfectBaseField k] (n : ℕ) (p : ℕ) [Fact p.Prime] [CharP k p] (hE : Desingularization.AbsorbingWords.ExistsHahnEmbedding.{u})
    (hB : Desingularization.SemistableReduction.EquivariantActions.LargeAndComplete.{u}) (hStableChartAdaptedToAxes : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ => ExistsStableChartAdaptedToAxes k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hMonomialUniformization : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) (h1 : PointIsValuation k) (h2 : IntermediateFieldEssFiniteType k) (h3 : ChartOfImageComesFromChart k) (h4 : ImageChartCorrespondence k)
    (h5 : LocalUniformizationOfValuedFunctionFields k n) (h6 : LocalUniformizationGaussExtension k) (h7 : GaussBoundOfTorusInvariant k) (h8 : MinimalCenteredSubalgebraOfTorusInvariantData k) (hFO : FullOfInvariantBall k)
    (hAut : FamilyRepresentedByIsometricAut k) (hHens : RepresentingAutPreservesHenselization k) (hGrp : RepresentingAutIsGroupFamily k) (hTor : RepresentingAutOfTorusIsTorus k) (hKept : StableChartPreservesFamily k)
    (hExtE : IsometricEmbeddingExtendsToGaussExtension k) (hFamExt : FamilyExtendsToGaussExtension k) (hTorFam : VariableTorusIsFamily k) (hRepExt : RepresentationExtends k) (hAxOf : ExistsImageDirectionWithSameRadii k)
    (hAxExt : ImageDirectionExtendsToGaussExtension k) : VisibleCoordinateChartsOnGaussExtension k n := by
  classical
  intro K _ _ j K₀ χ η A R₀ Ps hS hn hFB Ψ hΨ I _ σ l α cap g hax hcap0 hcap1 hg
  obtain ⟨hK, hloc, hMBd, hAR, -, hmin⟩ := h8 K₀ χ η A R₀ Ps hS
  obtain ⟨w, hw, hwk⟩ := h1 η hS.val
  obtain ⟨κ, _, _, hκ, hnr, hEmb, hAC⟩ := TorusInvariantFamilies.exists_algClosed_realHahnSeries_embedding k hE
  obtain ⟨P, hP⟩ := hEmb K (GaussTupleEmbedding.finite_trdeg_of_essFiniteType hK) w hwk
  have hPi : IsIsometricEmbedding η P := ⟨hS.val, fun f => by rw [← hw f, ← hP f]; rfl⟩
  have hBig : LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ) := (hB k κ p hnr).1
  have hT : ExistsStableChartAdaptedToAxes k (Desingularization.AbsorbingWords.RealHahnSeries κ) := hStableChartAdaptedToAxes k κ p hnr
  obtain ⟨hL, hEL, hK₀', hind, hall, htrL, hAff⟩ :=
    TorusInvariantFamilies.imageField_properties_of_torusInvariantData k K₀ χ η A R₀ Ps P hMonomialUniformization h2 h5 h6 h7 h8 hS hn hPi hBig.triv
  have hFull := TorusInvariantFamilies.isFullValuation_of_isInvariantUnderBall k η P _ _ hFO hPi hL hK hFB hEL hAff
  obtain ⟨a, ha⟩ := TorusInvariantFamilies.exists_isGaussTuple k hBig _ htrL (TorusInvariantFamilies.numParams Ps)
  obtain ⟨S, b, FF, hSf, hb, hrep, hgrp, htor⟩ := TorusInvariantFamilies.exists_families_of_torusInvariantData K₀ χ η A R₀ Ps P _ a
    (TorusInvariantFamilies.numVars_le_numParams Ps) hAut hHens hGrp hTor h8 hS hEmb hBig hPi hL ha
  obtain ⟨m, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  have hAx : ∀ q : Fin m, ∃ Ax : CoordinateTranslation (adjoinTuple (K₀.map P) (fun i => P (χ i))), Ax.cap = cap ∧
      IsImageDirection P (α (eI.symm q)) Ax ∧ ∀ t, 0 < t → (Ax.IsNormNonincreasing t ↔ IsInvariantUnderPolydisc η (fun _ => t) (α (eI.symm q))) :=
    fun q => hAxOf η P _ (σ (eI.symm q)) (l _) (α _) cap hPi hL (hax _) hcap0 hcap1
  choose Ax hAxc hAxr hAxf using hAx
  have hN : 0 < TorusInvariantFamilies.numParams Ps := by unfold TorusInvariantFamilies.numParams; omega
  obtain ⟨s, u, c, ℓ, C', FF', Tor, hc, hGu, hCD, hCS, hCu, hFF', hTor', hAxC⟩ :=
    hT (K₀.map P) j (fun i => P (χ i)) hK₀' hind hall hFull _ a hN ha _ FF hgrp htor m Ax g hg (A.map P) hAff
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
  have hGuL : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (K₀.map P) (fun i => P (χ i))).val u
      (fun b => ((c b : ℝ)).toNNReal) := by
    have : (fun b => ((c b : ℝ)).toNNReal) = c := funext fun b => Real.toNNReal_coe
    rw [this]
    exact Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le le_sup_left hGu
  obtain ⟨P', hP', hL', hPP', hPu⟩ := hExtE η η' i v (fun b => (c b : ℝ)) P _ u hPi hL hV hGx
    (fun b => (hcpos b).1) hGuL
  have hK' := BoundedSeriesMap.essFiniteType_of_isPureTranscendentalExtension i v hV hK
  have hGa' : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple (adjoinTuple (K₀.map P) (fun i => P (χ i))) u).val a 1 :=
    Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_symm ha hGu
  obtain ⟨C0, hC0, hRel⟩ := h3 η' P' _ hP' hL' hK' C'
  obtain ⟨-, hSees, hDenI⟩ := h4 η' P' _ C0 C' hP' hL' hRel
  have hDen0 : C0.HasMonomialDenominators (Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v)) :=
    (hDenI _).2 (by rw [ScaledDeformation.map_adjoin_image_union_range P P' u hPP' hPu A]; exact hCD)
  have hvR : ∀ b, v b ∈ C0.R := fun b => hDen0.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hR0 : ∀ f ∈ R₀, i f ∈ C0.R := fun f hf =>
    hmin (C0.R.comap i) (ScaledDeformation.hasCenter_comap hGx.1 C0.cen)
      (fun g hg => hDen0.1 (Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩))) hf
  have hR0' : i '' (R₀ : Set K) ⊆ C0.R := by rintro _ ⟨f, hf, rfl⟩; exact hR0 f hf
  have hSees' : ∀ ψ ∈ Ψ ∪ Finset.univ.image b, C0.IsAdaptedMonomial (i ψ) := fun ψ hψ =>
    (hSees _).2 (by rw [hPP']; exact hCS _ (Finset.mem_image_of_mem P hψ))
  refine ⟨C0, hC0, hDen0, fun ψ hψ => hSees' ψ (Finset.mem_union_left _ hψ),
    fun b => (hSees _).2 (by rw [hPu]; exact hCu b), fun q hq τ' hExt => ?_, fun b τ' hτi hτv => ?_,
    fun x α' hExt => ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hq
    obtain ⟨hid, hTT, R₀', hloc', hcen', hMBd', hfam', -, -, hmin'⟩ := hFamExt η η' i v (fun b => (c b : ℝ)) R₀
      (S t) (Ps.get t) τ' hV hGx hcpos hS.val hloc hS.cen hMBd (hSf t) hExt
    have hrep' := hRepExt η η' i v (fun b => (c b : ℝ)) R₀ (S t) (Ps.get t) τ' P P' _ _ a
      (TorusInvariantFamilies.paramEmbedding Ps (TorusInvariantFamilies.numVars_le_numParams Ps) t) (FF t).g (FF' t).g hV hGx hcpos hPi hL hP' hL' hPP' hEmb hBig hGa'
      hloc hS.cen hMBd (hSf t) hExt (hrep t) (fun f => (hFF' t).1 (P f) ((hL _).2 ⟨f, rfl⟩))
      (fun b => by rw [hPu]; exact (hFF' t).2.1 b)
    have hDS : C0.HasMonomialDenominators (Algebra.adjoin k (i '' (S t : Set K) ∪ Set.range v)) :=
      TorusInvariantFamilies.hasMonomialDenominators_of_pow_mul_mem C0 hDen0 (Algebra.adjoin_le (by
          rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
          · exact hR0 f ((hSf t).car.1 hf)
          · exact hvR b))
        (Algebra.subset_adjoin (Or.inl ⟨b t, (hb t).1, rfl⟩))
        (hSees' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))).1
        (ScaledDeformation.exists_pow_mul_mem_adjoin (hb t).1 (hb t).2.2)
    exact hKept η' P' _ a R₀' _ ⟨(Ps.get t).N, τ', hid, i (Ps.get t).T, (Ps.get t).ε, hTT⟩
      (TorusInvariantFamilies.paramEmbedding Ps (TorusInvariantFamilies.numVars_le_numParams Ps) t) (FF' t).g C0 C' hEmb hBig hP' hL' hK' hGa' hloc' hcen' hMBd' hfam'
      (hmin' C0.R C0.cen hR0' hvR) hDS hC0 hRel (FF' t).iso (FF' t).apply_param hrep' (hFF' t).2.2
  · obtain ⟨τ₁, hid, hTT, R₀', -, hloc', hcen', hMBd', hfam', -, -, hmin', hKS, hRepT⟩ := hTorFam η η' i v
      (fun b => (c b : ℝ)) R₀ A b τ' hV hGx hcpos hS.val hloc hS.cen hMBd hS.frac hAR hτi hτv
    obtain ⟨ll, hgL, hgu⟩ := (hTor' b).1
    have hrepT := hRepT P' _ a ll (Tor b).g hP' hL' hGa'
      (fun f => by rw [hPP']; exact hgL _ ((hL _).2 ⟨f, rfl⟩)) (fun b' => by simp only [hPu]; exact hgu b')
    have hk := hKept η' P' _ a R₀' _ ⟨1, τ₁, hid, 1, fun _ => true, hTT⟩
      ⟨fun _ => ll, fun x y _ => Subsingleton.elim x y⟩ (Tor b).g C0 C' hEmb hBig hP' hL' hK' hGa' hloc' hcen'
      hMBd' hfam' (hmin' C0.R C0.cen hR0' hvR) hDen0 hC0 hRel (Tor b).iso (Tor b).apply_param hrepT (hTor' b).2
    exact ⟨((hKS C0.R).1).1 hk.1, fun i => (((hKS C0.R).2 _).1 (hk.2 i))⟩
  · obtain ⟨-, -, hAx3⟩ := hAxC (eI x)
    have hr := hAxr (eI x)
    simp only [Equiv.symm_apply_apply] at hr
    obtain ⟨τ', hτE, hτc⟩ := hAxExt i v P P' _ _ le_sup_left u (α x) α' (Ax (eI x)) hL hL' hV hPP' hPu hr hExt
    have hmove : IsDeformation α' := ScaledDeformation.isDeformation_of_ext hV (hax x).1 α' hExt
    obtain ⟨hk1, hk2, hk3⟩ := hAx3 τ' hτE
    have hk := ScaledDeformation.scaledDeformation_properties_of_chartRel hRel hP' hL' τ' α' hmove hτc (v (ℓ (eI x))) (u (ℓ (eI x))) (hPu _) hk1 hk2
    exact ⟨hk.1, fun hlt => hk.2 (hk3 (by rw [hAxc]; exact hlt))⟩

end Desingularization.SemistableReduction.CubeTranslations
