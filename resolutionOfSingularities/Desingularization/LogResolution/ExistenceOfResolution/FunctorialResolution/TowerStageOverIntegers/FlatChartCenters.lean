import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.CoproductSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.DisjointUnionSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.QuasiProjectiveCoproducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.FlatChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.SmoothAndEtaleAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.NormalOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleInvarianceAtStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatChartCenters
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatPullback.isEmbeddedMorphism_comp {E E' E'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (g : E''.EE ⟶ E'.EE) (f : E'.EE ⟶ E.EE)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E') (E' := E'') g) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := E') f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E) (E' := E'') (g ≫ f) := by
  obtain ⟨hsg, ⟨w, hw, hTg⟩, hIg⟩ := hg
  obtain ⟨hsf, ⟨v, hv, hTf⟩, hIf⟩ := hf
  refine ⟨?_, ⟨g.appTop v * w, (hv.map _).mul hw, ?_⟩, ?_⟩
  · have := hsg; have := hsf; infer_instance
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.app_top_comp_apply, hTf, map_mul, hTg, mul_assoc]
  · rw [hIg, hIf, Scheme.IdealSheafData.comap_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatPullback.pairs_agree_on_flat_covers : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PullbackRulesAgreeOnPairs.{u} p := by
  intro K Adm J hfun κ E E' U f al be hmf hsf hsmf hal hbe heta hetb hfE hfE' hfU hqE' hqU hadm
  obtain ⟨n, hn, hsmn⟩ := hsmf
  have := heta
  have := hetb
  have := hsf
  obtain ⟨-, ⟨va, hva, hTa⟩, hIa⟩ := hal
  obtain ⟨-, ⟨vb, hvb, hTb⟩, hIb⟩ := hbe
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normal_of_smooth_over_normal
  have hRd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u} := fun X Y f _ _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced X Y f
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff
  have hTF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.NonZeroDivisorModuloIdealOfFlat.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.nonZeroDivisor_modulo_ideal_of_flat
  let E'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.disjointUnionSetup hN hRd hG hTF E' U al
  have hqp : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E''.s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isQuasiProjOver_coprod_desc hqE' hqU
  have hma : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E') (E' := E'') (coprod.desc (𝟙 E'.EE) al) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isSetupMorphism_pullbackSetupAlongEtale hN hRd hG hTF E' (E'.EE ⨿ U.EE) (coprod.desc (𝟙 E'.EE) al) _ _ _ _ _
  have hfE'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E'' := by
    obtain ⟨k, -, -, hke, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap E'.I (coprod.desc (𝟙 E'.EE) al) E''.I rfl
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.isFlatFF_of_etale E' E'' k (hke inferInstance) hfE'
  have key : vb * U.T = ((hvb.unit * hva.unit⁻¹ : Γ(U.EE, ⊤)ˣ) : Γ(U.EE, ⊤)) * (va * U.T) := by
    rw [Units.val_mul, mul_assoc, ← mul_assoc ((hva.unit⁻¹ : Γ(U.EE, ⊤)ˣ) : Γ(U.EE, ⊤)),
      IsUnit.val_inv_mul, one_mul, IsUnit.unit_spec]
  have hmb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom (E := E') (E' := E'') (coprod.desc (𝟙 E'.EE) be) := by
    refine ⟨inferInstanceAs (Smooth (coprod.desc (𝟙 E'.EE) be)),
      ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := E'.EE) (Y := U.EE)).symm (1, ((hvb.unit * hva.unit⁻¹ : Γ(U.EE, ⊤)ˣ) : Γ(U.EE, ⊤))),
        ?_, ?_⟩, ?_⟩
    · refine IsUnit.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sectionsEquiv (X := E'.EE) (Y := U.EE)).symm ?_
      exact Prod.isUnit_iff.mpr ⟨isUnit_one, (hvb.unit * hva.unit⁻¹).isUnit⟩
    · show (coprod.desc (𝟙 E'.EE) be).appTop E'.T = _ * (coprod.desc (𝟙 E'.EE) al).appTop E'.T
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.sections_ext_coprod
      · rw [map_mul]
        erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.inl_app_top_sectionsEquiv_symm]
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.app_top_comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.app_top_comp_apply, coprod.inl_desc, coprod.inl_desc]
        exact (one_mul _).symm
      · rw [map_mul]
        erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.inr_app_top_sectionsEquiv_symm]
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.app_top_comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.app_top_comp_apply, coprod.inr_desc, coprod.inr_desc, hTa, hTb]
        exact key
    · show E'.I.comap (coprod.desc (𝟙 E'.EE) al) = E'.I.comap (coprod.desc (𝟙 E'.EE) be)
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.idealSheafData_ext_coprod
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inl]
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inr, ← hIa, ← hIb]
  have hsa : SmoothOfRelativeDimension 0 (coprod.desc (𝟙 E'.EE) al) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.etale_coprod_desc_id al)
  have hsb : SmoothOfRelativeDimension 0 (coprod.desc (𝟙 E'.EE) be) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.etale_coprod_desc_id be)
  have hua : Surjective (coprod.desc (𝟙 E'.EE) al) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.surjective_coprod_desc_id al
  have hub : Surjective (coprod.desc (𝟙 E'.EE) be) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.surjective_coprod_desc_id be
  have hsua : Surjective (coprod.desc (𝟙 E'.EE) al ≫ f) := inferInstance
  have hsub : Surjective (coprod.desc (𝟙 E'.EE) be ≫ f) := inferInstance
  have hsma : SmoothOfRelativeDimension (0 + n) (coprod.desc (𝟙 E'.EE) al ≫ f) := inferInstance
  have hsmb : SmoothOfRelativeDimension (0 + n) (coprod.desc (𝟙 E'.EE) be ≫ f) := inferInstance
  have hJa : J κ E'' = ((J κ E).comap f).comap (coprod.desc (𝟙 E'.EE) al) :=
    (hfun κ E E'' (coprod.desc (𝟙 E'.EE) al ≫ f) hfE hfE'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatPullback.isEmbeddedMorphism_comp _ f hma hmf) hsua
      ⟨0 + n, by omega, hsma⟩ hqp hadm).trans (Scheme.IdealSheafData.comap_comp (J κ E) _ f)
  have hJb : J κ E'' = ((J κ E).comap f).comap (coprod.desc (𝟙 E'.EE) be) :=
    (hfun κ E E'' (coprod.desc (𝟙 E'.EE) be ≫ f) hfE hfE'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatPullback.isEmbeddedMorphism_comp _ f hmb hmf) hsub
      ⟨0 + n, by omega, hsmb⟩ hqp hadm).trans (Scheme.IdealSheafData.comap_comp (J κ E) _ f)
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inr ((J κ E).comap f) (𝟙 E'.EE) al, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.comap_coprod_desc_comap_inr ((J κ E).comap f) (𝟙 E'.EE) be]
  exact congrArg (fun I => Scheme.IdealSheafData.comap I (coprod.inr : U.EE ⟶ E'.EE ⨿ U.EE)) (hJa.symm.trans hJb)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.chartPairs_of_flatPullback (p : ℕ) [Fact p.Prime] (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ExistsSetupWithExtraCoordinate.{u} p) (hCo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimEqOfEtaleOverlap.{u} p)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IdealEqOfLocallyEq.{u}) (hPE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PullbackRulesAgreeOnPairs.{u} p) (hFU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatOverBaseOfEtale.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatRulesPairInvariant.{u} p := by
  intro hEt XX π ch K Adm J hR κ hκ k l F a b ha hb hπ
  obtain ⟨h2, h3⟩ := hR
  have h3' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPullbackRule p K Adm J := fun κ E E' f y1 y2 y3 y4 y5 y6 y7 => (h3 κ E E' f y1 y2 y3 y4 y5 y6 y7).1
  by_cases hkl : k = l
  · subst hkl
    have hprin : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter (ch.E k)})).comap a =
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter (ch.E k)})).comap b := by
      rw [← ch.comap_eq_parameterIdeal k, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hπ]
    obtain ⟨E', e', pr, F', g, σ, a', b', he', he'T, hfl', hqp', hmor, hsurj, hsm, hσ, ha', hb', h0, h1, hpa, hpb⟩ :=
      hU (ch.E k) ch.R (ch.e k) (ch.e_open k) (ch.e_coord k) (ch.flatOverBase k) (ch.quasiProjective k) F a b ha hb hprin
    have hloc : (J (κ k) (ch.E k)).comap (a' ≫ E'.I.subschemeι ≫ pr) =
        (J (κ k) (ch.E k)).comap (b' ≫ E'.I.subschemeι ≫ pr) := by
      apply hL
      intro x
      obtain ⟨U, al, be, ιU, hal, hbe, hmal, hmbe, hqpU, hιU, hx, hUa, hUb⟩ :=
        hEt E' (ch.R + 1) e' he' he'T F' a' b' ha' hb' h0 h1 x
      have hflU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase U := hFU E' U al F' a' ιU hfl' ha' hιU hUa
      have hpe := hPE K Adm J h3' (κ k) (ch.E k) E' U pr al be hmor hsurj ⟨1, le_rfl, hsm⟩ hmal hmbe hal hbe
        (ch.flatOverBase k) hfl' hflU hqp' hqpU (hκ k)
      have hUa' : U.I.subschemeι ≫ al ≫ pr = ιU ≫ a' ≫ E'.I.subschemeι ≫ pr := by
        rw [← Category.assoc, hUa]; simp only [Category.assoc]
      have hUb' : U.I.subschemeι ≫ be ≫ pr = ιU ≫ b' ≫ E'.I.subschemeι ≫ pr := by
        rw [← Category.assoc, hUb]; simp only [Category.assoc]
      refine ⟨_, ιU, hιU, hx, ?_⟩
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← hUa', ← hUb',
        Scheme.IdealSheafData.comap_comp (J (κ k) (ch.E k)) U.I.subschemeι (al ≫ pr),
        Scheme.IdealSheafData.comap_comp (J (κ k) (ch.E k)) U.I.subschemeι (be ≫ pr), hpe]
    have hg : ((J (κ k) (ch.E k)).comap (a ≫ (ch.E k).I.subschemeι)).comap g =
        ((J (κ k) (ch.E k)).comap (b ≫ (ch.E k).I.subschemeι)).comap g := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← hpa, ← hpb, hloc]
    have := congrArg (fun I => Scheme.IdealSheafData.comap I σ) hg
    rw [← Scheme.IdealSheafData.comap_comp ((J (κ k) (ch.E k)).comap (a ≫ (ch.E k).I.subschemeι)) σ g,
      ← Scheme.IdealSheafData.comap_comp ((J (κ k) (ch.E k)).comap (b ≫ (ch.E k).I.subschemeι)) σ g, hσ,
      Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at this
    exact this
  · have hiff : ∀ z : F, ch.ι k (a z) ∈ (π.support : Set XX) ↔ ch.ι l (b z) ∈ (π.support : Set XX) := by
      intro z
      have e1 : z ∈ ((π.comap (a ≫ ch.ι k)).support : Set F) ↔ z ∈ ((π.comap (b ≫ ch.ι l)).support : Set F) := by
        rw [hπ]
      simpa [Scheme.IdealSheafData.support_comap] using e1
    have hnone : ∀ z : F, ch.ι k (a z) ∉ (π.support : Set XX) := by
      intro z hz
      have hz' := (hiff z).1 hz
      have := hCo (ch.E k) (ch.E l) ch.R ch.R (ch.e k) (ch.e l) (ch.e_open k) (ch.e_open l) F a b ha hb z
        ((ch.mem_support_iff k (a z)).1 hz) ((ch.mem_support_iff l (b z)).1 hz')
      exact hkl (ch.codim_injective k l (by omega))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.comap_eq_top_of_disjoint_support _ (a ≫ (ch.E k).I.subschemeι) (fun z hz => hnone z ((ch.mem_support_iff k (a z)).2
        ((h2 (κ k) (ch.E k) (ch.flatOverBase k) (hκ k)).2.1 hz))),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.comap_eq_top_of_disjoint_support _ (b ≫ (ch.E l).I.subschemeι) (fun z hz => hnone z ((hiff z).2 ((ch.mem_support_iff l (b z)).2
        ((h2 (κ l) (ch.E l) (ch.flatOverBase l) (hκ l)).2.1 hz))))]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.flatPart_of_chartPairs (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCoverExists.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.FlatRulesPairInvariant.{u} p)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CenterIdealDescends.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NormalizedBlowupRegularOfLocal.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleInvariantOfPairwiseInvariant.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsFlatPartResolution.{u} p := by
  intro hI0 hTE hEt j R W w hsh XX q hq
  obtain ⟨ch⟩ := hC j R W w hsh XX q hq
  obtain ⟨K, Adm, J, hadm, h2, h3⟩ := hTE 1
  choose κ hκ using fun k => hadm (ch.E k) (ch.flatOverBase k) (ch.quasiProjective k)
  have hpair : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.IsPairwiseInvariant ch (fun k => J (κ k) (ch.E k)) := hP hEt XX _ ch K Adm J ⟨h2, h3⟩ κ hκ
  obtain ⟨Jf, hJf, hsupp⟩ := hD XX _ ch (fun k => J (κ k) (ch.E k))
    (fun k => (h2 (κ k) (ch.E k) (ch.flatOverBase k) (hκ k)).2.1)
    (fun k l => hpair k l _ _ _ (ch.etale_pullback k l).1 (ch.etale_pullback k l).2 (by rw [pullback.condition]))
  obtain ⟨Xf, πf, hnbl, hreg, hnd⟩ := hB j R W w hsh XX q hq ch Jf hsupp (fun k => by
    obtain ⟨-, -, B, b, hb, hr⟩ := h2 (κ k) (ch.E k) (ch.flatOverBase k) (hκ k)
    exact ⟨B, b, by rw [hJf k]; exact hb, hr⟩)
  exact ⟨Jf, Xf, πf, hnbl, hreg, hsupp, hnd,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etaleLocalInvariant_of_etaleInvariant hI0 j R W w XX q Jf (hG XX _ ch (fun k => J (κ k) (ch.E k)) hpair Jf hJf hsupp)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.flatPart_of_flatCharts (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCoverExists.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ExistsSetupWithExtraCoordinate.{u} p)
    (hCo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimEqOfEtaleOverlap.{u} p) (hPE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PullbackRulesAgreeOnPairs.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CenterIdealDescends.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NormalizedBlowupRegularOfLocal.{u} p)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleInvariantOfPairwiseInvariant.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsFlatPartResolution.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.flatPart_of_chartPairs p hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.chartPairs_of_flatPullback p hU hCo _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_sheaf_eq_of_locally_eq hPE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.isFlatFF_of_etale_open_restriction p)) hD hB hG

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.canonicalCenters_of_flatPart (p : ℕ) [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.VerticalResolutionExists.{u} p) (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsFlatPartResolution.{u} p)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.GlueHorizontalAndVerticalResolutions.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariantMul.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsCanonicalCenter.{u} p := by
  intro hI0 hTE hFp hEt j R W w hsh XX q hq
  obtain ⟨Jv, Xv, πv, hnv, hrv, hsv, hdv, hiv⟩ := hV hI0 hFp j R W w hsh XX q hq
  obtain ⟨Jf, Xf, πf, hnf, hrf, hsf, hdf, hif⟩ := hFl hI0 hTE hEt j R W w hsh XX q hq
  obtain ⟨Xp, π₂, hn, hr, hs, hd, hc⟩ := hG j R W w hsh XX q hq Jf Jv Xf Xv πf πv hnf hrf hsf hdf hnv hrv hsv hdv
  exact ⟨Jf * Jv, Xp, π₂, hn, hr, hs, hd, hc, hM j R W w XX q Jf Jv hif hiv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.canonicalCenters_of_flatCharts (p : ℕ) [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.VerticalResolutionExists.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.GlueHorizontalAndVerticalResolutions.{u} p)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCoverExists.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.ExistsSetupWithExtraCoordinate.{u} p) (hCo : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CodimEqOfEtaleOverlap.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CenterIdealDescends.{u} p)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NormalizedBlowupRegularOfLocal.{u} p) (hGI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.EtaleInvariantOfPairwiseInvariant.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsCanonicalCenter.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.canonicalCenters_of_flatPart p hV (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.flatPart_of_flatCharts p hC hU hCo _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatPullback.pairs_agree_on_flat_covers hD hB hGI) hG _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.etaleLocalInvariant_mul

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.mixedCharLocalCanonicity_of (hS : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ShrunkNeighborhoodExists.{u} p) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageNormalAwayFromSingularLocus.{u})
    (hN : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.CanonicalNormalizedBlowupExists.{u} p) (hJ : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ExistsCanonicalCenter.{u} p)
    (hK : ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.PushforwardIdealEtaleInvariant.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ResolutionLocalizes.{u}) (hI0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.LocallyCanonicalMixedChar.{u} := by
  intro p _ hTE hFp hZ1 hA25 hEt hNB j R V ξ hξ hpξ
  obtain ⟨W, a, w, haw, -, hsh⟩ := hS p j R V ξ hξ hpξ
  have hgen : R.IsGenericSingular W w := hsh.2.1
  have hpw : CharP (W.X.residueField w) p := hsh.2.2.2
  obtain ⟨hnoeth, -, hnd, hsupp, hnorm⟩ := hF j R W w hgen
  have hinv0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleInvariantAtStage R W w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.isEtaleInvariantAtStage_of_comap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R) (fun W Y a => hI0 j R W Y a) W w
  obtain ⟨XX, q, hq⟩ := hN p j R W w hsh
  obtain ⟨Jx, Xp, π₂, hπ₂, hreg, hJsupp, hJnd, hcart, hJinv⟩ := hJ p hI0 hTE hFp hEt j R W w hsh XX q hq
  obtain ⟨_, -, hok⟩ := R.ok W
  obtain ⟨-, -, -, -, hred, -, -⟩ := hok j
  have : IsNoetherian ((R.T W).Y j) := hnoeth
  have : IsReduced ((R.T W).Y j) := hred
  have : IsProper q := hq.2.1
  obtain ⟨d₀, hd₀⟩ := hNB ((R.T W).Y j) XX Xp q π₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) Jx hnd hJnd hnorm hJsupp hq.1 hπ₂
  obtain ⟨hKinv, hKsupp⟩ := hK p hI0 j R W w hsh XX q hq Jx hJsupp hJinv d₀
  have hcart' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap (π₂ ≫ q)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hcart
  obtain ⟨Xp', π', hnbl', hreg', hcart'', hnorm', hKs', hIs'⟩ :=
    hL j R W w hgen hnoeth _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) Xp (π₂ ≫ q) (hd₀ d₀ le_rfl) hreg hcart' hnorm hKsupp hsupp
  have hK' := hZ1 p j R W w _ hgen hpw (hKs'.trans hIs') hKinv
  have hI' := hZ1 p j R W w _ hgen hpw hIs' hinv0
  obtain ⟨J, hJok, hJi⟩ := hA25 j R W w hgen _ _ Xp' π' hnbl' hreg' hcart'' hnorm' hKs' hIs' hK' hI'
  exact ⟨W, a, w, haw, J, hJok, hJi⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatChartCenters
