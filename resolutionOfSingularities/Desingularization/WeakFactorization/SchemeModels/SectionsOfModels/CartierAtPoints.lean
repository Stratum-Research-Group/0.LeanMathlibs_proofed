import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalSpans.RegularSncPrincipalBlowup
import Desingularization.LogResolution.RegularSystemMonomials.AffinePrincipalOpens
import Desingularization.SemistableReduction.RegularSncBlowups.IdealOfAffineSections
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.DominationAndCompatibility
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels

universe u

namespace SectionsOfModels
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_affineOpen_le {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)) hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

theorem spanIn_image_ideal_span {A : Type u} [CommRing A] (ψ : A →+* K) (R : Subalgebra k K) (hψ : ∀ a, ψ a ∈ R)
    (T : Set A) : _root_.Desingularization.LogRegularModels.spanIn R (ψ '' (Ideal.span T : Set A)) = _root_.Desingularization.LogRegularModels.spanIn R (ψ '' T) := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul]
      have e : ψ c * ψ x = (⟨ψ c, hψ c⟩ : R) • ψ x := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Ideal.subset_span)

variable {Y W : Scheme.{u}} [IsIntegral Y] [IsIntegral W]

theorem sectionValue_appLE (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (g : W ⟶ Y) (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M1 g) {V : Y.Opens}
    {U : W.Opens} (e : U ≤ g ⁻¹ᵁ V) {w : W} (hw : w ∈ U) (s : Γ(Y, V)) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 U (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw) ((g.appLE V U e).hom s) =
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M V (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem (show g.base w ∈ V from e hw)) s := by
  rw [← Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField_germ M1 w U hw,
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germ_appLE_apply g e hw s,
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField_stalkMap_of_isCompatible M M1 g hC,
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField_germ]

theorem sectionValue_mem_point (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) {U : W.Opens} {w : W} (hw : w ∈ U) (s : Γ(W, U)) :
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 U (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw) s ∈ M1.stalkSubalgebra w := by
  exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_mem_stalkSubalgebra M1 hw s

end SectionsOfModels

private theorem exists_basicOpen_sectionsToField_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : Scheme.{u}} [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K)
    (U0 : W.affineOpens) {w : W} (hw : w ∈ (U0 : W.Opens)) {r : K} (hr : r ∈ M1.stalkSubalgebra w) :
    ∃ (b : Γ(W, (U0 : W.Opens))) (hb : w ∈ W.basicOpen b) (x : Γ(W, W.basicOpen b)),
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (W.basicOpen b)
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hb) x = r := by
  obtain ⟨z, rfl⟩ :=
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mem_stalkSubalgebra M1).mp hr
  obtain ⟨U, hwU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq W.presheaf z
  obtain ⟨b, hbU, hwb⟩ := U0.2.exists_basicOpen_le (V := U) ⟨w, hwU⟩ hw
  refine ⟨b, hwb, (W.presheaf.map (homOfLE hbU).op).hom s, ?_⟩
  exact (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_restrict M1 hbU _ s).trans
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField_germ M1 w U hwU s).symm

private theorem exists_basicOpen_forall_sectionsToField_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : Scheme.{u}} [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K)
    (U0 : W.affineOpens) {w : W} (hw : w ∈ (U0 : W.Opens)) (S : Finset K)
    (hS : ∀ r ∈ S, r ∈ M1.stalkSubalgebra w) :
    ∃ (h : Γ(W, (U0 : W.Opens))) (hh : w ∈ W.basicOpen h), ∀ r ∈ S, ∃ x : Γ(W, W.basicOpen h),
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (W.basicOpen h)
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hh) x = r := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, ?_, fun r hr => by simp at hr⟩
    rw [Scheme.basicOpen_of_isUnit _ isUnit_one]
    exact hw
  | @insert r S _ ih =>
    intro hS
    obtain ⟨h1, hh1, H1⟩ := ih (fun r' hr' => hS r' (Finset.mem_insert_of_mem hr'))
    obtain ⟨b, hb, x, hx⟩ := exists_basicOpen_sectionsToField_eq M1 U0 hw (hS r (Finset.mem_insert_self r S))
    have hmul : W.basicOpen (h1 * b) = W.basicOpen h1 ⊓ W.basicOpen b := Scheme.basicOpen_mul W h1 b
    have hw' : w ∈ W.basicOpen (h1 * b) := by rw [hmul]; exact ⟨hh1, hb⟩
    have le1 : W.basicOpen (h1 * b) ≤ W.basicOpen h1 := by rw [hmul]; exact inf_le_left
    have le2 : W.basicOpen (h1 * b) ≤ W.basicOpen b := by rw [hmul]; exact inf_le_right
    refine ⟨h1 * b, hw', fun r' hr' => ?_⟩
    rcases Finset.mem_insert.mp hr' with rfl | hr'
    · exact ⟨(W.presheaf.map (homOfLE le2).op).hom x,
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_restrict M1 le2 _ x).trans hx⟩
    · obtain ⟨y, hy⟩ := H1 r' hr'
      exact ⟨(W.presheaf.map (homOfLE le1).op).hom y,
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_restrict M1 le1 _ y).trans hy⟩

private theorem exists_basicOpen_ideal_map_eq_span {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : Scheme.{u}} [IsIntegral W]
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K)
    (U0 : W.affineOpens) {w : W} (hw : w ∈ (U0 : W.Opens)) (T : Finset Γ(W, (U0 : W.Opens))) {f0 : K}
    (hf0 : f0 ≠ 0)
    (hT : _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w)
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (U0 : W.Opens)
          (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw) ''
          (T : Set Γ(W, (U0 : W.Opens)))) =
      _root_.Desingularization.LogRegularModels.spanIn (M1.stalkSubalgebra w) {f0}) :
    ∃ (h : Γ(W, (U0 : W.Opens))) (_ : w ∈ W.basicOpen h) (s : Γ(W, W.basicOpen h)), s ≠ 0 ∧
      Ideal.map (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom (Ideal.span (T : Set Γ(W, (U0 : W.Opens)))) =
        Ideal.span {s} := by
  classical
  set O := M1.stalkSubalgebra w with hO
  set ψ := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (U0 : W.Opens)
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hw) with hψ
  have hT' : Submodule.span O (ψ '' (T : Set Γ(W, (U0 : W.Opens)))) = Submodule.span O {f0} :=
    SetLike.coe_injective hT
  have hd : ∀ t ∈ T, ∃ d : K, d ∈ O ∧ ψ t = d * f0 := by
    intro t ht
    have hmem : ψ t ∈ Submodule.span O {f0} := hT' ▸ Submodule.subset_span ⟨t, ht, rfl⟩
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨e, e.2, he.symm⟩
  choose! d hdO hd using hd
  have hc : ∃ c : Γ(W, (U0 : W.Opens)) → K, (∀ t ∈ T, c t ∈ O) ∧ ∑ t ∈ T, c t * ψ t = f0 := by
    have hmem : f0 ∈ Submodule.span O ((T.image ψ : Finset K) : Set K) := by
      rw [Finset.coe_image, hT']
      exact Submodule.mem_span_singleton_self f0
    obtain ⟨e, -, he⟩ := Submodule.mem_span_finset.mp hmem
    refine ⟨fun t => (e (ψ t) : K), fun t _ => (e (ψ t)).2, ?_⟩
    rw [← he, Finset.sum_image (by
      intro x _ y _ hxy
      exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_injective M1 _ _ hxy)]
    rfl
  obtain ⟨c, hcO, hc⟩ := hc
  obtain ⟨h, hh, H⟩ := exists_basicOpen_forall_sectionsToField_eq M1 U0 hw (T.image d ∪ T.image c) (by
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      exact hdO t ht
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      exact hcO t ht)
  set ψh := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1 (W.basicOpen h)
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hh) with hψh
  set res := (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom with hresdef
  have hres : ∀ x, ψh (res x) = ψ x := fun x =>
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_restrict M1
      (W.basicOpen_le h) _ x
  have hD : ∀ t ∈ T, ∃ D, ψh D = d t := fun t ht =>
    H (d t) (Finset.mem_union_left _ (Finset.mem_image_of_mem d ht))
  have hC : ∀ t ∈ T, ∃ C, ψh C = c t := fun t ht =>
    H (c t) (Finset.mem_union_right _ (Finset.mem_image_of_mem c ht))
  choose! D hD using hD
  choose! C hC using hC
  have hsum : ψh (∑ t ∈ T, C t * res t) = f0 := by
    rw [map_sum, ← hc]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [map_mul, hC t ht, hres]
  refine ⟨h, hh, ∑ t ∈ T, C t * res t, ?_, ?_⟩
  · intro h0
    apply hf0
    rw [← hsum, h0, map_zero]
  · rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      refine ⟨D t, Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_injective
        M1 (W.basicOpen h) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hh) ?_⟩
      rw [map_mul, hD t ht, hsum, hres, hd t ht]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact Ideal.sum_mem _ (fun t ht => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, ht, rfl⟩))

open SectionsOfModels in
theorem cartier_at_points : CartierAtPoint.{u} := by
  unfold CartierAtPoint
  intro k _ _ K _ _ Y W _ _ M M1 g a hC hdom hprinc
  unfold Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor
  intro w
  obtain ⟨V, hyV, -⟩ := exists_affineOpen_le (g w) ⊤ trivial
  obtain ⟨U0, hwU0, hU0le⟩ := exists_affineOpen_le w (g ⁻¹ᵁ (V : Y.Opens)) hyV
  obtain ⟨f0, hf0, hP⟩ := hprinc w
  have : LocallyOfFiniteType M1.s := M1.ft
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian M1.s
  have : IsNoetherianRing Γ(W, (U0 : W.Opens)) := IsLocallyNoetherian.component_noetherian U0
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian ((a.comap g).ideal U0) : ((a.comap g).ideal U0).FG)
  set O := M1.stalkSubalgebra w with hO
  have hη := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hwU0
  set ψ := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M1
    (U0 : W.Opens) hη with hψdef
  have hψO : ∀ x, ψ x ∈ O := fun x => sectionValue_mem_point M1 hwU0 x
  have hηV := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.genericPoint_mem hyV
  set ψV := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M
    (V : Y.Opens) hηV with hψVdef
  set φ := (g.appLE (V : Y.Opens) (U0 : W.Opens) hU0le).hom with hφ
  have h1 : ψ '' (φ '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) = ψV '' (a.ideal V : Set Γ(Y, (V : Y.Opens))) := by
    rw [Set.image_image]
    exact Set.image_congr (fun t _ => sectionValue_appLE M M1 g hC hU0le hwU0 t)
  have hloc : M.idealOfIdealSheaf a (M.stalkSubalgebra (g w)) =
      _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra (g w))
        (ψV '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) :=
    Desingularization.SemistableReduction.SchemeModels.AffineCharts.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_image
      M a V (g w) hyV
  have hB : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a) O =
      _root_.Desingularization.LogRegularModels.spanIn O (ψV '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) := by
    simp only [_root_.Desingularization.LogRegularModels.pullback, _root_.Desingularization.LogRegularModels.spanIn]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨R, ⟨y', rfl⟩, hdomR, hfR⟩
      have hy' : y' = g w :=
        Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.eq_base_of_dominates M M1 g y' w hC hdomR
      subst hy'
      rw [hloc] at hfR
      exact Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.spanIn_subset_of_le hdomR.1 hfR
    · apply Submodule.span_mono
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨M.stalkSubalgebra (g w), ⟨g w, rfl⟩, hdom w, ?_⟩
      rw [hloc]
      exact Submodule.subset_span ⟨t, ht, rfl⟩
  have e1 : Ideal.span (T : Set Γ(W, (U0 : W.Opens))) = Ideal.span (φ '' (a.ideal V : Set Γ(Y, (V : Y.Opens)))) := by
    rw [show Ideal.span (T : Set Γ(W, (U0 : W.Opens))) = (a.comap g).ideal U0 from hT,
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE a g V U0 hU0le]
    rfl
  have hTspan : _root_.Desingularization.LogRegularModels.spanIn O (ψ '' (T : Set Γ(W, (U0 : W.Opens)))) =
      _root_.Desingularization.LogRegularModels.spanIn O {f0} := by
    rw [← spanIn_image_ideal_span ψ O hψO (T : Set Γ(W, (U0 : W.Opens))), e1,
      spanIn_image_ideal_span ψ O hψO, h1, ← hB, hP]
  obtain ⟨h, hh, s, hs0, hs⟩ := exists_basicOpen_ideal_map_eq_span M1 U0 hwU0 T hf0 hTspan
  have : Nonempty ((W.affineBasicOpen h : W.affineOpens) : W.Opens) := ⟨⟨w, hh⟩⟩
  refine ⟨W.affineBasicOpen h, s, hh, mem_nonZeroDivisors_of_ne_zero hs0, ?_⟩
  rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← hT]
  exact hs

end Desingularization.WeakFactorization.SchemeModels
