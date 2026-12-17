import Desingularization.WeakFactorization.SchemeModels.SncBoundaryDivisors.BoundarySheaf
import Desingularization.WeakFactorization.StarSubdivision.SncAtCharts
import Desingularization.SemistableReduction.SncBlowups.LogCoordinateMonomials
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization.SchemeModels

universe u

namespace SncBoundaryDivisors
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W]

private lemma pes_stalkToFunctionField_germ_eq {S : Scheme.{u}} [IsIntegral S] {U : S.Opens} {x : S} (hx : x ∈ U)
    (s : Γ(S, U)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom s) =
      (S.presheaf.germ U (genericPoint S) (SectionSubalgebras.genericPoint_mem hx)).hom s := by
  unfold stalkToFunctionField
  have h := TopCat.Presheaf.germ_stalkSpecializes S.presheaf hx
    ((genericPoint_spec S).specializes (Set.mem_univ x))
  exact congrArg (fun f => f.hom s) h

private lemma pes_sectionsToField_mem_stalkSubalgebra {S : Scheme.{u}} [IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
    {U : S.Opens} {x : S} (hx : x ∈ U) (t : Γ(S, U)) :
    SectionSubalgebras.sectionsToField M U (SectionSubalgebras.genericPoint_mem hx) t ∈ M.stalkSubalgebra x := by
  rw [FunctionFieldModel.stalkSubalgebra]
  refine Algebra.subset_adjoin ⟨(S.presheaf.germ U x hx).hom t, ?_⟩
  simp only [SectionSubalgebras.sectionsToField, RingHom.comp_apply]
  rw [pes_stalkToFunctionField_germ_eq hx]

private lemma pes_germ_mem_map_germ (I : Y.IdealSheafData) {U V : Y.affineOpens} {y : Y}
    (hU : y ∈ (U : Y.Opens)) (hV : y ∈ (V : Y.Opens)) {s : Γ(Y, (U : Y.Opens))} (hs : s ∈ I.ideal U) :
    (Y.presheaf.germ (U : Y.Opens) y hU).hom s ∈
      Ideal.map (Y.presheaf.germ (V : Y.Opens) y hV).hom (I.ideal V) := by
  obtain ⟨W₀, hW₀, hyW, hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (U : Y.Opens) ⊓ (V : Y.Opens) from ⟨hU, hV⟩)
  let W₁ : Y.affineOpens := ⟨W₀, hW₀⟩
  have hWU : W₁ ≤ U := fun _ h => (hle h).1
  have hWV : W₁ ≤ V := fun _ h => (hle h).2
  rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWU) y hyW s]
  have h1 : (Y.presheaf.map (homOfLE hWU).op).hom s ∈ I.ideal W₁ := I.ideal_le_comap_ideal hWU hs
  rw [← I.map_ideal hWV] at h1
  have h2 := Ideal.mem_map_of_mem (Y.presheaf.germ (W₁ : Y.Opens) y hyW).hom h1
  have e : Y.presheaf.map (homOfLE hWV).op ≫ Y.presheaf.germ (W₁ : Y.Opens) y hyW =
      Y.presheaf.germ (V : Y.Opens) y hV := TopCat.Presheaf.germ_res _ _ _ _
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e] at h2
  exact h2

private lemma pes_spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S T : Set K}
    (hS : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' T) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆
      _root_.Desingularization.LogRegularModels.spanIn R' T := by
  intro x hx
  rw [_root_.Desingularization.LogRegularModels.spanIn] at hx ⊢
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' T
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have := Submodule.smul_mem (Submodule.span R' T) (⟨r, h r.2⟩ : R') hx
    simpa [Subalgebra.smul_def] using this

private lemma pes_image_map_subset_spanIn {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) (χ : B →+* K)
    (R : Subalgebra k K) (hχ : ∀ b, χ b ∈ R) (J : Ideal A) :
    χ '' (Ideal.map ψ J : Set B) ⊆ _root_.Desingularization.LogRegularModels.spanIn R ((χ.comp ψ) '' J) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [_root_.Desingularization.LogRegularModels.spanIn]
  change χ x ∈ Submodule.span R _
  change x ∈ Submodule.span B (ψ '' J) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul]
    have := Submodule.smul_mem (Submodule.span R ((χ.comp ψ) '' J)) (⟨χ c, hχ c⟩ : R) hx
    simpa [Subalgebra.smul_def] using this

theorem pull_eq_span_comap (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M1 g)
    (hdom : ∀ w, _root_.Desingularization.LogRegularModels.Dominates (M1.stalkSubalgebra w) (M.stalkSubalgebra (g.base w))) (a : Y.IdealSheafData) (w : W) :
    ∃ (U : W.affineOpens) (hwU : w ∈ (U : W.Opens)),
      _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a) (M1.stalkSubalgebra w) =
        _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (U : W.Opens) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hwU) ''
          ((a.comap g).ideal U : Set Γ(W, (U : W.Opens)))) := by
  classical
  obtain ⟨V₀, hV₀, hyV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show g.base w ∈ (⊤ : Y.Opens) from trivial)
  let V : Y.affineOpens := ⟨V₀, hV₀⟩
  obtain ⟨U₀, hU₀, hwU, hUV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
    (show w ∈ g ⁻¹ᵁ (V : Y.Opens) from hyV)
  let U : W.affineOpens := ⟨U₀, hU₀⟩
  refine ⟨U, hwU, ?_⟩
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE a g V U hUV]
  have hηY : genericPoint Y ∈ (V : Y.Opens) := SectionSubalgebras.genericPoint_mem hyV
  have hcomp : ∀ s : Γ(Y, (V : Y.Opens)),
      SectionSubalgebras.sectionsToField M1 (U : W.Opens) (SectionSubalgebras.genericPoint_mem hwU)
        ((g.appLE (V : Y.Opens) (U : W.Opens) hUV).hom s) =
      SectionSubalgebras.sectionsToField M (V : Y.Opens) hηY s := by
    intro s
    have h := hC w ((Y.presheaf.germ (V : Y.Opens) (g.base w) hyV).hom s)
    have e0 := Scheme.Hom.germ_stalkMap_apply g (V : Y.Opens) w hyV s
    have e1 := pes_stalkToFunctionField_germ_eq (S := W) (U := g ⁻¹ᵁ (V : Y.Opens)) (x := w) hyV
      ((g.app (V : Y.Opens)).hom s)
    have e2 := pes_stalkToFunctionField_germ_eq (S := Y) (U := (V : Y.Opens)) (x := g.base w) hyV s
    erw [e0, e1, e2] at h
    simp only [SectionSubalgebras.sectionsToField, RingHom.comp_apply]
    rw [← h]
    congr 1
    simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    erw [TopCat.Presheaf.germ_res_apply]
  have hsec := pes_sectionsToField_mem_stalkSubalgebra M1 hwU
  have hT : (SectionSubalgebras.sectionsToField M1 (U : W.Opens) (SectionSubalgebras.genericPoint_mem hwU)).comp
      (g.appLE (V : Y.Opens) (U : W.Opens) hUV).hom '' (a.ideal V : Set Γ(Y, (V : Y.Opens))) =
      SectionSubalgebras.sectionsToField M (V : Y.Opens) hηY '' (a.ideal V : Set Γ(Y, (V : Y.Opens))) := by
    refine Set.image_congr fun s _ => ?_
    simpa using hcomp s
  have hRHS := pes_image_map_subset_spanIn (g.appLE (V : Y.Opens) (U : W.Opens) hUV).hom
    (SectionSubalgebras.sectionsToField M1 (U : W.Opens) (SectionSubalgebras.genericPoint_mem hwU))
    (M1.stalkSubalgebra w) hsec (a.ideal V)
  rw [hT] at hRHS
  have hA := pes_spanIn_subset_spanIn_of_le (le_refl (M1.stalkSubalgebra w)) hRHS
  have hB : _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w)
      (SectionSubalgebras.sectionsToField M (V : Y.Opens) hηY '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) ⊆
      _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w)
      (SectionSubalgebras.sectionsToField M1 (U : W.Opens) (SectionSubalgebras.genericPoint_mem hwU) ''
        (Ideal.map (g.appLE (V : Y.Opens) (U : W.Opens) hUV).hom (a.ideal V) : Set Γ(W, (U : W.Opens)))) := by
    refine pes_spanIn_subset_spanIn_of_le (le_refl (M1.stalkSubalgebra w)) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Submodule.subset_span ⟨_, Ideal.mem_map_of_mem _ hs, hcomp s⟩
  have hL : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a)
      (M1.stalkSubalgebra w) ⊆ _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w)
      (SectionSubalgebras.sectionsToField M (V : Y.Opens) hηY '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) := by
    rw [_root_.Desingularization.LogRegularModels.pullback]
    refine pes_spanIn_subset_spanIn_of_le (le_refl (M1.stalkSubalgebra w)) ?_
    rintro f ⟨R, hR, hD, hf⟩
    obtain ⟨y', rfl⟩ : R ∈ Set.range M.stalkSubalgebra := hR
    have hy' : y' = g.base w :=
      dominationDeterminesPoint k K Y M (M1.stalkSubalgebra w) y' (g.base w)
        (isLocalRing_stalkSubalgebra k K W M1 w) hD (hdom w)
    obtain ⟨x, hx, hf⟩ := hf
    have hxy : x = g.base w := (stalkSubalgebra_injective M hx).trans hy'
    subst hxy
    refine pes_spanIn_subset_spanIn_of_le hD.1 ?_ hf
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨U', hU', s, hs, rfl⟩ := hz
    have hg := pes_germ_mem_map_germ a (V := V) hU' hyV hs
    have hχ : ∀ b, (M.φ.comp (stalkToFunctionField (g.base w)).hom) b ∈ M1.stalkSubalgebra w := by
      intro b
      apply (hdom w).1
      rw [FunctionFieldModel.stalkSubalgebra]
      exact Algebra.subset_adjoin ⟨b, rfl⟩
    have h3 := pes_image_map_subset_spanIn (Y.presheaf.germ (V : Y.Opens) (g.base w) hyV).hom
      (M.φ.comp (stalkToFunctionField (g.base w)).hom) (M1.stalkSubalgebra w) hχ (a.ideal V) ⟨_, hg, rfl⟩
    have hT' : (M.φ.comp (stalkToFunctionField (g.base w)).hom).comp
        (Y.presheaf.germ (V : Y.Opens) (g.base w) hyV).hom '' (a.ideal V : Set Γ(Y, (V : Y.Opens))) =
        SectionSubalgebras.sectionsToField M (V : Y.Opens) hηY '' (a.ideal V : Set Γ(Y, (V : Y.Opens))) := by
      refine Set.image_congr fun s _ => ?_
      simp only [RingHom.comp_apply, SectionSubalgebras.sectionsToField]
      rw [pes_stalkToFunctionField_germ_eq]
    rw [hT'] at h3
    simpa using h3
  have hR : _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w)
      (SectionSubalgebras.sectionsToField M (V : Y.Opens) hηY '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) ⊆
      _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a)
      (M1.stalkSubalgebra w) := by
    rw [_root_.Desingularization.LogRegularModels.pullback]
    refine pes_spanIn_subset_spanIn_of_le (le_refl (M1.stalkSubalgebra w)) ?_
    rintro _ ⟨c, hc, rfl⟩
    refine Submodule.subset_span ⟨M.stalkSubalgebra (g.base w), ?_, hdom w, g.base w, rfl, ?_⟩
    · rw [FunctionFieldModel.spaceOfStalks]
      exact ⟨_, rfl⟩
    · refine Submodule.subset_span ?_
      simp only [Set.mem_iUnion]
      refine ⟨V, hyV, c, hc, ?_⟩
      simp only [SectionSubalgebras.sectionsToField, RingHom.comp_apply]
      rw [pes_stalkToFunctionField_germ_eq]
  exact Set.Subset.antisymm (hL.trans hB) (hA.trans hR)

theorem boundary_sheaf_comap (g : W ⟶ Y) (V₂ : Y.Opens) : complementIdealSheaf (g ⁻¹ᵁ V₂) = ((complementIdealSheaf V₂).comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, complementIdealSheaf]
  congr 1
  apply TopologicalSpace.Closeds.ext
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, complementIdealSheaf,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

end SncBoundaryDivisors

private theorem sim_stalkToFunctionField_germ {W : Scheme.{u}} [IsIntegral W] {w : W} {U : W.Opens} (hw : w ∈ U)
    (a : Γ(W, U)) :
    (stalkToFunctionField w).hom ((W.presheaf.germ U w hw).hom a) =
      (W.presheaf.germ U (genericPoint W) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw)).hom a := by
  rw [stalkToFunctionField, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

private theorem sim_sectionsToField_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {W : Scheme.{u}} [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) {w : W} {U : W.Opens} (hw : w ∈ U)
    (a : Γ(W, U)) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 U
      (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw) a ∈ M1.stalkSubalgebra w := by
  rw [Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel.stalkSubalgebra]
  apply Algebra.subset_adjoin
  refine ⟨W.presheaf.germ U w hw a, ?_⟩
  simp only [Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField, RingHom.comp_apply]
  exact congrArg M1.φ (sim_stalkToFunctionField_germ hw a)

private theorem sim_sectionsToField_res {k K : Type u} [Field k] [Field K] [Algebra k K] {W : Scheme.{u}} [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) {U V : W.Opens} (h : V ≤ U)
    (hη : genericPoint W ∈ V) (a : Γ(W, U)) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 V hη
        ((W.presheaf.map (homOfLE h).op).hom a) =
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 U (h hη) a := by
  simp only [Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField, RingHom.comp_apply]
  congr 1
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private theorem sim_idealOfIdealSheaf_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {W : Scheme.{u}} [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (I : W.IdealSheafData)
    (U : W.affineOpens) {w : W} (hw : w ∈ (U : W.Opens)) :
    M1.idealOfIdealSheaf I (M1.stalkSubalgebra w) =
      _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w)
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (U : W.Opens)
          (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw) ''
          (I.ideal U : Set Γ(W, (U : W.Opens)))) := by
  set R := M1.stalkSubalgebra w
  set ψ := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (U : W.Opens)
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw)
  
  have key : ∀ (U' : W.affineOpens) (h : w ∈ (U' : W.Opens)) (a : Γ(W, (U' : W.Opens))), a ∈ I.ideal U' →
      M1.φ ((stalkToFunctionField w).hom ((W.presheaf.germ (U' : W.Opens) w h).hom a)) ∈
        Submodule.span R (ψ '' (I.ideal U : Set Γ(W, (U : W.Opens)))) := by
    intro U' h a ha
    obtain ⟨f, hfle, hwf⟩ := U.2.exists_basicOpen_le ⟨w, h⟩ hw
    let D : W.affineOpens := W.affineBasicOpen f
    have hDU : D ≤ U := W.affineBasicOpen_le f
    have hDU' : D ≤ U' := hfle
    have hwD : w ∈ (D : W.Opens) := hwf
    have hηD := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hwD
    have ha' : (W.presheaf.map (homOfLE hDU').op).hom a ∈ I.ideal D := I.ideal_le_comap_ideal hDU' ha
    rw [← I.map_ideal hDU] at ha'
    rw [sim_stalkToFunctionField_germ h]
    have e1 : M1.φ ((W.presheaf.germ (U' : W.Opens) (genericPoint W)
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem h)).hom a) =
        Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (D : W.Opens) hηD
          ((W.presheaf.map (homOfLE hDU').op).hom a) := by
      exact (sim_sectionsToField_res M1 (U := (U' : W.Opens)) (V := (D : W.Opens)) hDU' hηD a).symm
    rw [e1]
    generalize (W.presheaf.map (homOfLE hDU').op).hom a = b at ha'
    refine Submodule.span_induction (p := fun b _ =>
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (D : W.Opens) hηD b ∈
        Submodule.span R (ψ '' (I.ideal U : Set Γ(W, (U : W.Opens))))) ?_ ?_ ?_ ?_ ha'
    · rintro _ ⟨c, hc, rfl⟩
      have e := sim_sectionsToField_res M1 (U := (U : W.Opens)) (V := (D : W.Opens)) hDU hηD c
      refine (congrArg (fun t => t ∈ Submodule.span R (ψ '' (I.ideal U : Set Γ(W, (U : W.Opens))))) e).mpr ?_
      exact Submodule.subset_span ⟨c, hc, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_eq_mul, map_mul]
      have hr := sim_sectionsToField_mem M1 hwD r
      have : (⟨_, hr⟩ : R) • Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1
          (D : W.Opens) hηD x ∈ Submodule.span R (ψ '' (I.ideal U : Set Γ(W, (U : W.Opens)))) := Submodule.smul_mem _ _ hx
      exact this
  ext f
  rw [Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel.idealOfIdealSheaf]
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain rfl := Desingularization.SemistableReduction.SchemeModels.stalkSubalgebra_injective M1 hx
    rw [_root_.Desingularization.LogRegularModels.spanIn] at hf ⊢
    refine (Submodule.span_le.mpr ?_) hf
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨U', h, a, ha, rfl⟩ := hz
    exact key U' h a ha
  · intro hf
    refine ⟨w, rfl, ?_⟩
    rw [_root_.Desingularization.LogRegularModels.spanIn] at hf ⊢
    refine (Submodule.span_mono ?_) hf
    rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨U, hw, a, ha, ?_⟩
    rw [sim_stalkToFunctionField_germ hw]; rfl
open SncBoundaryDivisors in
theorem snc_ideal_on_model : SncPullbackBoundaryOnModel.{u} := by
  intro k _ _ K _ _ Y _ _ M B X W _ M1 g a V₂ _ _ T hsnc w
  obtain ⟨-, -, hC, hdom, -, -, -⟩ := T
  haveI : IsSeparated M1.s := M1.4
  haveI : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated M1.s
  have hregW : ∀ y : W, IsRegularLocalRing (W.presheaf.stalk y) := fun y => (hsnc y).1
  have hW := Desingularization.LogResolution.LocallyPrincipalBlowup.isRegularWithNormalCrossings_of_support_eq_union_nonRegular
    M1 ((g ⁻¹ᵁ V₂ : Set W)ᶜ) (complementIdealSheaf (g ⁻¹ᵁ V₂))
    (fun y => by rw [mem_boundary_sheaf_support]; simp [hregW y])
    (boundary_sheaf_eq_vanishingIdeal _) w (snc_pair_of_complement hsnc w)
  obtain ⟨U, hwU, hpull⟩ := pull_eq_span_comap M M1 g hC hdom (complementIdealSheaf V₂) w
  refine snc_of_radical_eq ?_ hW.2.2
  rw [hpull, sim_idealOfIdealSheaf_eq M1 _ U hwU, boundary_sheaf_comap, Scheme.IdealSheafData.radical_ideal,
    radical_span_image_radical _ _ (sim_sectionsToField_mem M1 hwU)]

open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction Desingularization.LogRegularModels in
private theorem out_memSpecSelf (k : Type u) [Field k] : StalkSubalgebraMemSpecSelf k :=
  isLocalRing_stalkSubalgebra k

open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction Desingularization.LogRegularModels in
private theorem out_domDet (k : Type u) [Field k] : DominationDeterminesPoint k :=
  dominationDeterminesPoint k

private theorem out_exists_affine {S : Scheme.{u}} (y : S) : ∃ U : S.affineOpens, y ∈ (U : S.Opens) := by
  obtain ⟨U', hU', hyU', -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
    (show y ∈ (⊤ : S.Opens) from trivial)
  exact ⟨⟨U', hU'⟩, hyU'⟩

private theorem out_isUnitIn_of_isUnit {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {x : K} (hx : x ∈ R) (h : IsUnit (⟨x, hx⟩ : R)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨u, hu⟩ := h
  have h1 : x * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [hu] at this
    simpa using this
  refine ⟨hx, left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Rˣ) : R).2

private theorem out_one_mem_iff {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (I : S.IdealSheafData) (y : S) :
    (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra y) ↔ y ∉ I.support := by
  obtain ⟨U, hU⟩ := out_exists_affine y
  rw [sim_idealOfIdealSheaf_eq M I U hU, Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  set R := M.stalkSubalgebra y
  set ψ := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M (U : S.Opens)
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hU)
  have hψ : ∀ f : Γ(S, (U : S.Opens)), ψ f =
      Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M y
        ((S.presheaf.germ (U : S.Opens) y hU).hom f) := by
    intro f
    simp only [ψ, Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField,
      Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField, RingHom.comp_apply,
      sim_stalkToFunctionField_germ hU]
  have hunit : ∀ f : Γ(S, (U : S.Opens)), y ∈ S.basicOpen f ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn R (ψ f) := by
    intro f
    rw [Scheme.mem_basicOpen _ _ _ hU,
      Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isUnit_iff_isUnit_stalkToField M y, hψ]
  constructor
  · intro h1 hall
    haveI := Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalRing_stalkSubalgebra M y
    have key : ∀ x ∈ Submodule.span R (ψ '' (I.ideal U : Set Γ(S, (U : S.Opens)))),
        ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        refine ⟨sim_sectionsToField_mem M hU f, fun hu => hall f hf ?_⟩
        rw [hunit]
        exact out_isUnitIn_of_isUnit _ hu
      | zero => exact ⟨zero_mem _, zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        exact ⟨add_mem hx1 hy1, add_mem hx2 hy2⟩
      | smul r x _ hx =>
        obtain ⟨hx1, hx2⟩ := hx
        refine ⟨by simpa [Subalgebra.smul_def] using R.mul_mem r.2 hx1, ?_⟩
        exact Ideal.mul_mem_left _ r hx2
    obtain ⟨h1R, h1m⟩ := key 1 h1
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1m)
  · intro hnot
    push Not at hnot
    obtain ⟨f, hf, hyf⟩ := hnot
    obtain ⟨h1, h2, h3⟩ := (hunit f).1 hyf
    have hmem : (⟨(ψ f)⁻¹, h3⟩ : R) • ψ f ∈ Submodule.span R (ψ '' (I.ideal U : Set Γ(S, (U : S.Opens)))) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)
    rw [Subalgebra.smul_def, show ((⟨(ψ f)⁻¹, h3⟩ : R) : K) = (ψ f)⁻¹ from rfl, smul_eq_mul, inv_mul_cancel₀ h2] at hmem
    exact hmem

open SncBoundaryDivisors in
theorem snc_output : SncComplementOfSnc.{u} := by
  intro k _ _ K _ _ Y _ _ M B X W _ M1 g a V₂ _ _ T h w
  obtain ⟨-, -, -, hdom, hmem, -, -⟩ := T
  haveI hloc : IsLocalRing (M1.stalkSubalgebra w) :=
    Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalRing_stalkSubalgebra M1 w
  obtain ⟨U, hU⟩ := out_exists_affine w
  have hη := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hU
  have hEFT : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType (M1.stalkSubalgebra w) :=
    ⟨_, Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.sectionsSubalgebra_fg M1 U.2 hη,
      Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.spansFractionField_sectionsSubalgebra
        M1 U.2 hη,
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkSubalgebra_mem_spec M1 U.2 hU⟩
  obtain ⟨C, hCQ⟩ := h _ (hmem w)
  have hNorm := (Desingularization.WeakFactorization.StarSubdivision.snc_ingredients (k := k)).1 C hEFT hCQ
  have hPt :=
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.isPt_of_essPt_of_normal hEFT hNorm
  obtain ⟨hregR, m, z, S, hspan, hdim, hrad⟩ :=
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k
      K _ (M1.stalkSubalgebra w) hPt).1 ⟨C, hCQ⟩
  let e := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M1 w
  haveI := hregR
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), S, ?_, ?_, ?_⟩
  · have hr : Set.range (fun i => e.symm (z i)) = e.symm '' Set.range z := Set.range_comp _ _
    rw [hr, ← Ideal.map_span, hspan, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro w' hw'
    have hgsp : g.base w' ⤳ g.base w := hw'.map g.base.hom.continuous
    have key := Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.one_mem_idealOfIdealSheaf_iff_isUnit_of_dominates
      M (out_memSpecSelf k) (out_domDet k) (complementIdealSheaf V₂) hgsp M1 hw' (hdom w) (hdom w')
      (∏ i ∈ S, z i).2 hrad
    rw [out_one_mem_iff, mem_boundary_sheaf_support, not_not] at key
    rw [← map_prod, Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isUnit_iff_isUnit_stalkToField M1 w',
      Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.stalkToField_stalkSpecializes,
      ← Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.coe_stalkEquivStalkSubalgebra,
      RingEquiv.apply_symm_apply, ← key]
    exact Iff.rfl

end Desingularization.WeakFactorization.SchemeModels
