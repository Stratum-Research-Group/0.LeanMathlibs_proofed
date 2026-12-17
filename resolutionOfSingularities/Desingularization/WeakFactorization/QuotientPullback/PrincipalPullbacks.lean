import Desingularization.WeakFactorization.QuotientPullback.SncAtEndsProperty
import Desingularization.WeakFactorization.CobordismExistence.EquivariantResolutionFromChains
import Desingularization.WeakFactorization.CobordismExistence.ProductFrameExists
import Desingularization.WeakFactorization.CobordismIdeals.StalkGenerators
import Desingularization.WeakFactorization.SchemeModels.SncBoundaryDivisors.BoundarySheaf
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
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
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientPullback
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismIdeals Desingularization.WeakFactorization.CobordismExistence Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radical_subset_of_subset_span {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.radical R S ⊆ _root_.Desingularization.LogRegularModels.radical R T := by
  intro f hf
  obtain ⟨hfR, n, hn⟩ := hf
  refine ⟨hfR, n, ?_⟩
  have hle : Submodule.span R S ≤ Submodule.span R T := Submodule.span_le.mpr h
  exact hle hn

theorem radical_eq_of_one_mem {R : Subalgebra k K} {S T : Set K} (hS : (1 : K) ∈ S) (hT : (1 : K) ∈ T) :
    _root_.Desingularization.LogRegularModels.radical R S = _root_.Desingularization.LogRegularModels.radical R T := by
  ext f
  constructor
  · rintro ⟨hf, -⟩
    refine ⟨hf, 0, ?_⟩
    rw [pow_zero]
    exact Submodule.subset_span hT
  · rintro ⟨hf, -⟩
    refine ⟨hf, 0, ?_⟩
    rw [pow_zero]
    exact Submodule.subset_span hS

def logCoordOfRadicalEq {R : Subalgebra k K} {A B : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R A) (h : _root_.Desingularization.LogRegularModels.radical R A = _root_.Desingularization.LogRegularModels.radical R B) : _root_.Desingularization.LogRegularModels.LogCoordinates R B :=
  { C with bdry := C.bdry.imp fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h.symm.trans h3⟩ }

theorem good_of_radical_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R (π' R)) (hg : _root_.Desingularization.LogRegularModels.IsLogRegular π R) :
    _root_.Desingularization.LogRegularModels.IsLogRegular π' R := by
  obtain ⟨C⟩ := hg
  exact ⟨logCoordOfRadicalEq C h⟩

theorem radical_mul_eq_of_one_mem {A B : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hA : A R ⊆ R) (h1 : (1 : K) ∈ A R) (hB : B R ⊆ R) :
    _root_.Desingularization.LogRegularModels.radical R (Desingularization.SemistableReduction.BallPresentations.mulIdeal A B R) = _root_.Desingularization.LogRegularModels.radical R (B R) := by
  have hspan : Desingularization.SemistableReduction.BallPresentations.mulIdeal A B R = _root_.Desingularization.LogRegularModels.spanIn R (B R) := by
    unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal _root_.Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨a, ha, b, hb, rfl⟩
      have hmem : (⟨a, hA ha⟩ : R) • b ∈ Submodule.span R (B R) :=
        Submodule.smul_mem _ _ (Submodule.subset_span hb)
      rw [Subalgebra.smul_def, smul_eq_mul] at hmem
      exact hmem
    · rw [Submodule.span_le]
      intro b hb
      exact Submodule.subset_span ⟨1, h1, b, hb, (one_mul b).symm⟩
  have hss : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R (B R)) =
      _root_.Desingularization.LogRegularModels.spanIn R (B R) := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq]
  rw [hspan]
  unfold _root_.Desingularization.LogRegularModels.radical
  rw [hss]

theorem mem_radical_mul {A B : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {f : K}
    (h1 : f ∈ _root_.Desingularization.LogRegularModels.radical R (A R)) (h2 : f ∈ B R) : f ∈ _root_.Desingularization.LogRegularModels.radical R (Desingularization.SemistableReduction.BallPresentations.mulIdeal A B R) := by
  obtain ⟨hfR, n, hn⟩ := h1
  refine ⟨hfR, n + 1, ?_⟩
  have hle : Submodule.span R (A R) ≤
      (Submodule.span R {x | ∃ a ∈ A R, ∃ b ∈ B R, x = a * b}).comap (LinearMap.mulRight R f) := by
    rw [Submodule.span_le]
    intro a ha
    exact Submodule.subset_span ⟨a, ha, f, h2, rfl⟩
  have key := hle hn
  rw [Submodule.mem_comap, LinearMap.mulRight_apply, ← pow_succ] at key
  exact Submodule.subset_span key

end

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem dominates_trans_aux {M : Type u} [Field M] [Algebra k M] {A B C : Subalgebra k M}
    (h1 : _root_.Desingularization.LogRegularModels.Dominates A B)
    (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) :
    _root_.Desingularization.LogRegularModels.Dominates A C := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  exact ⟨h2a.trans h1a, h2b.trans h1b⟩

theorem liesInEnds_of_dominates {i : K →ₐ[k] L} {z : L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R₁ R' : Subalgebra k L}
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₁) (h : MemLocalRings i z Y I R₁) : MemLocalRings i z Y I R' := by
  obtain ⟨hle, hnu⟩ := hd
  rcases h with h | ⟨R, hR, ho, g, hg, hg0, hz, hf⟩
  · exact Or.inl (hle h)
  · exact Or.inr ⟨R, hR, dominates_trans_aux ⟨hle, hnu⟩ ho, g, hg, hg0, hle hz, fun f hf' => hle (hf f hf')⟩

theorem span_image_span_eq (F : GradedExtension k K L) {R₀ : Subalgebra k K} {R' : Subalgebra k L} (h : R₀.map F.embedding ≤ R')
    (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' _root_.Desingularization.LogRegularModels.spanIn R₀ S) = _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' S) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R₀ S at hx
    change F.embedding x ∈ Submodule.span R' (F.embedding '' S)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy =>
        have ha : F.embedding (a : K) ∈ R' := h (Subalgebra.mem_map.mpr ⟨a, a.2, rfl⟩)
        have hmem := Submodule.smul_mem (Submodule.span R' (F.embedding '' S)) (⟨_, ha⟩ : R') hy
        rw [Subalgebra.smul_def, smul_eq_mul] at hmem
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
        exact hmem
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

private theorem dominates_comap_aux {M N : Type u} [Field M] [Algebra k M] [Field N] [Algebra k N]
    (e : M →ₐ[k] N) {A B : Subalgebra k N} (h : _root_.Desingularization.LogRegularModels.Dominates A B) :
    _root_.Desingularization.LogRegularModels.Dominates (A.comap e) (B.comap e) := by
  obtain ⟨hle, hnu⟩ := h
  refine ⟨fun x hx => hle hx, ?_⟩
  rintro x ⟨hxB, hxu⟩
  have hx' : e x ∈ _root_.Desingularization.LogRegularModels.nonUnits B := by
    refine ⟨hxB, ?_⟩
    rintro ⟨-, hne, hinv⟩
    refine hxu ⟨hxB, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
    change e x⁻¹ ∈ B
    rw [map_inv₀]
    exact hinv
  obtain ⟨hA, hAu⟩ := hnu hx'
  refine ⟨hA, ?_⟩
  rintro ⟨-, hne, hinv⟩
  refine hAu ⟨hA, fun h0 => hne (by simpa using h0), ?_⟩
  rw [← map_inv₀]
  exact hinv

private theorem dominates_comap_of_map_aux {M N : Type u} [Field M] [Algebra k M] [Field N] [Algebra k N]
    (e : M →ₐ[k] N) {A : Subalgebra k N} {R : Subalgebra k M}
    (h : _root_.Desingularization.LogRegularModels.Dominates A (R.map e)) :
    _root_.Desingularization.LogRegularModels.Dominates (A.comap e) R := by
  obtain ⟨hle, hnu⟩ := h
  refine ⟨fun x hx => hle (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hxR, hxu⟩
  have hmem : e x ∈ R.map e := Subalgebra.mem_map.mpr ⟨x, hxR, rfl⟩
  have hx' : e x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map e) := by
    refine ⟨hmem, ?_⟩
    rintro ⟨-, hne, hinv⟩
    refine hxu ⟨hxR, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
    rw [← map_inv₀] at hinv
    obtain ⟨y, hy, hye⟩ := Subalgebra.mem_map.mp hinv
    have hyx : y = x⁻¹ := (e : M →+* N).injective hye
    exact hyx ▸ hy
  obtain ⟨hA, hAu⟩ := hnu hx'
  refine ⟨hA, ?_⟩
  rintro ⟨-, hne, hinv⟩
  refine hAu ⟨hA, fun h0 => hne (by simpa using h0), ?_⟩
  rw [← map_inv₀]
  exact hinv

private theorem valuation_comap_aux {M N : Type u} [Field M] [Algebra k M] [Field N] [Algebra k N]
    (e : M →ₐ[k] N) {O : Subalgebra k N} (hO : ∀ x : N, x ∈ O ∨ x⁻¹ ∈ O) :
    ∀ x : M, x ∈ O.comap e ∨ x⁻¹ ∈ O.comap e := by
  intro x
  rcases hO (e x) with h | h
  · exact Or.inl h
  · right
    change e x⁻¹ ∈ O
    rw [map_inv₀]
    exact h

private theorem eq_of_dominated_aux {e : K →ₐ[k] L} {Y : _root_.Desingularization.LogRegularModels.Model k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {S : Subalgebra k L}
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) {R R1 : Subalgebra k K}
    (hR : R ∈ Y) (hR1 : R1 ∈ Y) (h : _root_.Desingularization.LogRegularModels.Dominates (S.comap e) R)
    (h1 : _root_.Desingularization.LogRegularModels.Dominates (S.comap e) R1) : R = R1 := by
  obtain ⟨O, hOv, hOd⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hS
  exact hY.2 R hR R1 hR1 (O.comap e) (valuation_comap_aux e hOv)
    (dominates_trans_aux (dominates_comap_aux e hOd) h) (dominates_trans_aux (dominates_comap_aux e hOd) h1)

theorem pullback_eq_span_image (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R₂ : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₂) {R1 : Subalgebra k K} (hR1 : R1 ∈ Y) (ho : LiesOver F.embedding R₂ R1) :
    pullbackIdeal F.embedding Y D₂ R₂ = _root_.Desingularization.LogRegularModels.spanIn R₂ (F.embedding '' D₂ R1) := by
  have key : ∀ R ∈ Y, LiesOver F.embedding R₂ R → R = R1 := fun R hR hRo =>
    eq_of_dominated_aux hY hl hR hR1 (dominates_comap_of_map_aux F.embedding hRo)
      (dominates_comap_of_map_aux F.embedding ho)
  unfold pullbackIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hRo, g, hg, rfl⟩
    obtain rfl := key R hR hRo
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨R1, hR1, ho, g, hg, rfl⟩

theorem isLocal_of_mem_productWithLine (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {R₂ : Subalgebra k L} (h : R₂ ∈ productWithProjectiveLine F.embedding F.gradingElement Y) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₂ := by
  obtain ⟨R, -, hs, -⟩ := h
  rcases hs with hs | hs
  · exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.mp hs).1
  · exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.mp hs).1

private theorem spanIn_spanIn_of_le_aux {M : Type u} [Field M] [Algebra k M] {A B : Subalgebra k M} (h : A ≤ B)
    (X : Set M) :
    _root_.Desingularization.LogRegularModels.spanIn B (_root_.Desingularization.LogRegularModels.spanIn A X) =
      _root_.Desingularization.LogRegularModels.spanIn B X := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    change x ∈ Submodule.span A X at hx
    change x ∈ Submodule.span B X
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy =>
        have hmem := Submodule.smul_mem (Submodule.span B X) (⟨(a : M), h a.2⟩ : B) hy
        rw [Subalgebra.smul_def, smul_eq_mul] at hmem
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact hmem
  · exact Submodule.span_mono Submodule.subset_span

theorem pull_eq_pullback_and_span (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (productWithProjectiveLine F.embedding F.gradingElement Y)) {R' R₂ : Subalgebra k L} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hR₂ : R₂ ∈ productWithProjectiveLine F.embedding F.gradingElement Y)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₂) : _root_.Desingularization.LogRegularModels.pullback (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y D₂) R' = F.pullbackIdeal Y D₂ R' ∧
      ∃ R1 ∈ Y, LiesOver F.embedding R' R1 ∧ F.pullbackIdeal Y D₂ R' = _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' D₂ R1) := by
  have hR₂c := hR₂
  obtain ⟨R1, hR1, -, ho₂⟩ := hR₂c
  have ho : LiesOver F.embedding R' R1 := dominates_trans_aux hd ho₂
  have hloc₂ := isLocal_of_mem_productWithLine F hR₂
  have huniqP : ∀ R ∈ productWithProjectiveLine F.embedding F.gradingElement Y,
      _root_.Desingularization.LogRegularModels.Dominates R' R → R = R₂ := by
    intro R hR hdR
    obtain ⟨O, hOv, hOd⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hl
    exact hV.2 R hR R₂ hR₂ O hOv (dominates_trans_aux hOd hdR) (dominates_trans_aux hOd hd)
  have hdom1 : _root_.Desingularization.LogRegularModels.Dominates (R'.comap F.embedding) R1 :=
    dominates_comap_of_map_aux F.embedding ho
  have huniqY : ∀ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates (R'.comap F.embedding) R → R = R1 :=
    fun R hR h => eq_of_dominated_aux hY hl hR hR1 h hdom1
  have hF : F.pullbackIdeal Y D₂ R' = _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' D₂ R1) := by
    have hpb : _root_.Desingularization.LogRegularModels.pullback Y D₂ (F.degreeZero R') =
        _root_.Desingularization.LogRegularModels.spanIn (F.degreeZero R') (D₂ R1) := by
      unfold _root_.Desingularization.LogRegularModels.pullback
      congr 1
      ext f
      constructor
      · rintro ⟨R, hR, hdR, hf⟩
        obtain rfl := huniqY R hR hdR
        exact hf
      · intro hf
        exact ⟨R1, hR1, hdom1, hf⟩
    have hle : (F.degreeZero R').map F.embedding ≤ R' := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    unfold GradedExtension.pullbackIdeal
    rw [hpb]
    exact span_image_span_eq F hle (D₂ R1)
  have hL : _root_.Desingularization.LogRegularModels.pullback (productWithProjectiveLine F.embedding F.gradingElement Y)
      (pullbackIdeal F.embedding Y D₂) R' = _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' D₂ R1) := by
    have hset : {f | ∃ R ∈ productWithProjectiveLine F.embedding F.gradingElement Y,
        _root_.Desingularization.LogRegularModels.Dominates R' R ∧ f ∈ pullbackIdeal F.embedding Y D₂ R} =
        pullbackIdeal F.embedding Y D₂ R₂ := by
      ext f
      constructor
      · rintro ⟨R, hR, hdR, hf⟩
        obtain rfl := huniqP R hR hdR
        exact hf
      · intro hf
        exact ⟨R₂, hR₂, hd, hf⟩
    unfold _root_.Desingularization.LogRegularModels.pullback
    rw [hset, pullback_eq_span_image F hY D₂ hloc₂ hR1 ho₂]
    exact spanIn_spanIn_of_le_aux hd.1 _
  exact ⟨hL.trans hF.symm, R1, hR1, ho, hF⟩

theorem principal_pullback_of_principal (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety (productWithProjectiveLine F.embedding F.gradingElement Y)) {R' R₂ : Subalgebra k L} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hR₂ : R₂ ∈ productWithProjectiveLine F.embedding F.gradingElement Y)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₂) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (F.pullbackIdeal Y D₂) R' := by
  obtain ⟨-, R1, hR1, ho, hF⟩ := pull_eq_pullback_and_span F hY D₂ hV hl hR₂ hd
  obtain ⟨g, hg⟩ := hpr R1 hR1
  refine ⟨F.embedding g, ?_⟩
  rw [hF, hg, span_image_span_eq F ho.1, Set.image_singleton]

end

end Desingularization.WeakFactorization.QuotientPullback
