import Desingularization.WeakFactorization.SchemeModels.BoundaryIdealSheaves
import Desingularization.WeakFactorization.SchemeModels.SectionsOfModels.CartierAtPoints
import Desingularization.LogResolution.LocallyPrincipalBlowup.NormalCrossingsOfSupport
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.FacetThresholds
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.CoherenceOfIdealSheaves
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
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

theorem snc_of_radical_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R (π' R)) (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) :
    _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  obtain ⟨⟨r, c, d, e, Q, y, W, fg, sat, gen, maxl, res, sep, dim, a₀, ha₀, hu, hrad⟩, hC⟩ := hs
  exact ⟨⟨r, c, d, e, Q, y, W, fg, sat, gen, maxl, res, sep, dim, a₀, ha₀, hu, h.symm.trans hrad⟩, hC⟩

theorem mem_boundary_sheaf_support {Y : Scheme.{u}} (V₂ : Y.Opens) (y : Y) : y ∈ (complementIdealSheaf V₂).support ↔ y ∉ V₂ := by
  rw [← SetLike.mem_coe, complementIdealSheaf, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem boundary_sheaf_eq_vanishingIdeal {Y : Scheme.{u}} (V₂ : Y.Opens) :
    complementIdealSheaf V₂ = Scheme.IdealSheafData.vanishingIdeal (complementIdealSheaf V₂).support := by
  have hs : (complementIdealSheaf V₂).support = ⟨(V₂ : Set Y)ᶜ, V₂.isOpen.isClosed_compl⟩ := by
    apply TopologicalSpace.Closeds.ext
    rw [complementIdealSheaf, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [hs, complementIdealSheaf]

theorem snc_pair_of_complement {Y : Scheme.{u}} {V : Y.Opens} (h : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V) (y : Y) :
    Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution.IsSimpleNormalCrossingsAt Y ((V : Set Y)ᶜ) y := by
  obtain ⟨hr, m, z, S, hz, hdim, hV⟩ := h y
  refine ⟨hr, m, z, S, hz, hdim, fun y' hy' => ?_⟩
  rw [Set.mem_compl_iff, not_not]
  exact hV y' hy'

theorem genericPoint_mem_of_snc_complement {Y : Scheme.{u}} [IsIntegral Y] {V : Y.Opens} (h : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V) :
    genericPoint Y ∈ V := by
  obtain ⟨_, m, z, S, _, hdim, hV⟩ := h (genericPoint Y)
  have hF : IsField (Y.presheaf.stalk (genericPoint Y)) := by exact Field.toIsField Y.functionField
  rw [ringKrullDim_eq_zero_of_isField hF] at hdim
  have hm : m = 0 := by exact_mod_cast hdim.symm
  subst hm
  have hS : S = ∅ := by ext i; exact i.elim0
  rw [hV _ (specializes_refl _), hS, Finset.prod_empty, map_one]
  exact isUnit_one

theorem boundary_sheaf_ne_bot {Y : Scheme.{u}} [IsIntegral Y] {V : Y.Opens} (h : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V) :
    complementIdealSheaf V ≠ ⊥ := by
  intro hb
  have hg := genericPoint_mem_of_snc_complement h
  have : genericPoint Y ∈ (complementIdealSheaf V).support := by
    rw [hb, Scheme.IdealSheafData.support_bot]; trivial
  exact ((mem_boundary_sheaf_support V _).mp this) hg

theorem radical_span_eq (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.radical R S := by
  ext f
  simp only [_root_.Desingularization.LogRegularModels.radical.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1, Submodule.span_eq]

private theorem spanIn_val_image_aux (R : Subalgebra k K) (T : Set R) :
    _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val '' T) = Subtype.val '' ((Ideal.span T : Ideal R) : Set R) := by
  have e : (Subtype.val '' T : Set K) = (Algebra.linearMap R K) '' T := rfl
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, e, Submodule.span_image, Submodule.map_coe]
  rfl

private theorem radical_val_image_aux (R : Subalgebra k K) (T : Set R) :
    _root_.Desingularization.LogRegularModels.radical R (Subtype.val '' T) = Subtype.val '' (((Ideal.span T).radical : Ideal R) : Set R) := by
  ext f
  rw [_root_.Desingularization.LogRegularModels.radical.eq_1, spanIn_val_image_aux]
  constructor
  · rintro ⟨hf, n, x, hx, hxe⟩
    have hx' : x = (⟨f, hf⟩ : R) ^ n := Subtype.ext (by simpa using hxe)
    refine ⟨⟨f, hf⟩, ⟨n, ?_⟩, rfl⟩
    rw [← hx']
    exact hx
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    exact ⟨x.2, n, x ^ n, hn, by simp⟩

theorem radical_span_image_radical {A : Type u} [CommRing A] (ψ : A →+* K) (R : Subalgebra k K) (hψ : ∀ a, ψ a ∈ R)
    (J : Ideal A) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R (ψ '' (J.radical : Set A))) = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R (ψ '' (J : Set A))) := by
  rw [radical_span_eq, radical_span_eq]
  let ψ' : A →+* R := ψ.codRestrict R hψ
  have himg : ∀ I : Set A, ψ '' I = Subtype.val '' (ψ' '' I) := by
    intro I
    rw [Set.image_image]
    rfl
  have hmap : ∀ I : Ideal A, Ideal.span (ψ' '' (I : Set A)) = Ideal.map ψ' I := fun _ => rfl
  rw [himg, himg, radical_val_image_aux, radical_val_image_aux, hmap, hmap]
  congr 2
  refine le_antisymm ?_ (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
  calc (Ideal.map ψ' J.radical).radical ≤ (Ideal.map ψ' J).radical.radical :=
        Ideal.radical_mono (Ideal.map_radical_le ψ')
    _ = (Ideal.map ψ' J).radical := Ideal.radical_idem _

end SncBoundaryDivisors

open SncBoundaryDivisors in
theorem snc_ideal_on_base : SncBoundaryOnSpace.{u} := by
  intro k _ _ K _ _ Y _ _ M V₂ hreg hN h
  have hpt : ∀ R ∈ M.spaceOfStalks, IsPrincipalAt (M.idealOfIdealSheaf (complementIdealSheaf V₂)) R ∧
      _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
        (M.idealOfIdealSheaf (complementIdealSheaf V₂)) R := by
    intro R hR
    obtain ⟨x, rfl⟩ : R ∈ Set.range M.stalkSubalgebra := by
      rw [← FunctionFieldModel.spaceOfStalks.eq_1]; exact hR
    have key := Desingularization.LogResolution.LocallyPrincipalBlowup.isRegularWithNormalCrossings_of_support_eq_union_nonRegular
      M ((V₂ : Set Y)ᶜ) (complementIdealSheaf V₂)
      (fun y => by rw [mem_boundary_sheaf_support]; simp [hreg y])
      (boundary_sheaf_eq_vanishingIdeal V₂) x (snc_pair_of_complement h x)
    exact key.2
  exact ⟨idealOfIdealSheafCoherent k
      (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) K Y M _
      (boundary_sheaf_ne_bot h) hN,
    fun R hR => (hpt R hR).2, fun R hR => (hpt R hR).1⟩

end Desingularization.WeakFactorization.SchemeModels
