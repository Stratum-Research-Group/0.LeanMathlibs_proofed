import Desingularization.WeakFactorization.BlowupSteps.PermissibleCenters
import Desingularization.WeakFactorization.Schemes.BlowupStep.BlowupSteps
import Desingularization.WeakFactorization.SchemeModels.RegularBlowups
import Desingularization.WeakFactorization.SchemeModels.SectionsOfModels.CartierAtPoints
import Desingularization.WeakFactorization.SchemeModels.RegularSubschemes
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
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
open AlgebraicGeometry CategoryTheory

namespace Desingularization.WeakFactorization.BlowupSteps
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization Desingularization.WeakFactorization.SchemeModels Desingularization.WeakFactorization.Schemes.BlowupStep

universe u

private lemma isCompatible_comp' {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' S'' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] [IsIntegral S'']
    (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (M'' : FunctionFieldModel S'' k K)
    (f : S' ⟶ S) (f' : S'' ⟶ S') (h : IsCompatible M M' f) (h' : IsCompatible M' M'' f') :
    IsCompatible M M'' (f' ≫ f) := by
  unfold IsCompatible at h h' ⊢
  intro x t
  have e : (CommRingCat.Hom.hom ((f' ≫ f).stalkMap x)) t = (f'.stalkMap x).hom ((f.stalkMap (f' x)).hom t) := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  rw [e, h' x]
  exact h (f' x) t

private lemma isFractionRing_of_le_chart {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A) (hle : A ≤ R) : IsFractionRing R K := by
  obtain ⟨-, hfrac, -⟩ := hA
  refine IsFractionRing.of_field R K (fun z => ?_)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

private lemma isIntegrallyClosed_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) : IsIntegrallyClosed R := by
  obtain ⟨-, -, -, -, f5⟩ := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hle : A ≤ R := SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR
  obtain ⟨p, hp, -, -, hloc⟩ := f5 hle hR
  haveI : IsFractionRing A K := isFractionRing_of_le_chart hA le_rfl
  have hint := hA.2.2
  haveI : IsIntegrallyClosed A := (isIntegrallyClosed_iff K).mpr (fun {x} hx => ⟨⟨x, hint x hx⟩, rfl⟩)
  letI : Algebra A R := (Subalgebra.inclusion hle).toAlgebra
  exact @isIntegrallyClosed_of_isLocalization A R _ _ _ _ _ p.primeCompl
    (fun s hs => mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0 ▸ p.zero_mem))) hloc

private lemma isNormal_of_mem_normalVariety {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    (∀ x : K, _root_.IsIntegral R x → x ∈ R) ∧ IsIntegrallyClosed R := by
  obtain ⟨s, -, -, hs, hXeq⟩ := hX.1
  rw [hXeq] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hAs, hRA⟩ := hR
  have hIC := isIntegrallyClosed_of_mem_spec (hs A hAs) hRA
  haveI := isFractionRing_of_le_chart (hs A hAs)
    (SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA)
  refine ⟨fun x hx => ?_, hIC⟩
  obtain ⟨y, rfl⟩ := (isIntegrallyClosed_iff K).mp hIC hx
  exact y.2

private lemma eq_of_dominates_of_mem_normalVariety {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R R₁ R' : Subalgebra k K}
    (hR : R ∈ X) (hR₁ : R₁ ∈ X) (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (h : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (h₁ : _root_.Desingularization.LogRegularModels.Dominates R' R₁) : R = R₁ := by
  obtain ⟨O, hO, hOR'⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isValuationSubalgebra_dominates k hloc
  exact hX.2 R hR R₁ hR₁ O hO (SectionSubalgebras.dominates_trans hOR' h) (SectionSubalgebras.dominates_trans hOR' h₁)

private lemma spanIn_eq_singleton_of_mem_normalizedBlowup {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    {C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' R₁ : Subalgebra k K}
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C)
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hR₁ : R₁ ∈ X)
    (h₁ : _root_.Desingularization.LogRegularModels.Dominates R' R₁) :
    ∃ j : K, j ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn R' (C R₁) =
      _root_.Desingularization.LogRegularModels.spanIn R' {j} := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR'
  obtain ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩ := hR'
  obtain rfl := eq_of_dominates_of_mem_normalVariety hX hR hR₁ hloc hd h₁
  subst hA
  refine ⟨j, hj0, ModelsOfBirational.spanIn_eq_singleton_of_subset_of_mem
    (ModelsOfBirational.subset_spanIn_singleton_of_adjoin_div_le (R := (R : Set K)) hj0 ?_) hj⟩
  exact (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _).trans
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'A)

private lemma principal_pullback_of_dominates_mem {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.PerfectBaseField k] {Y : Scheme.{u}} [IsIntegral Y]
    (M : FunctionFieldModel Y k K) {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hJ : ∀ R ∈ X, ∃ f, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J R =
      _root_.Desingularization.LogRegularModels.spanIn R {f})
    {R R'' : Subalgebra k K} (hR : R ∈ X) (hR'' : R'' ∈ _root_.Desingularization.LogRegularModels.spec R'')
    (hd : _root_.Desingularization.LogRegularModels.Dominates R'' R) :
    ∃ f, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J R'' =
      _root_.Desingularization.LogRegularModels.spanIn R'' {f} := by
  obtain ⟨f, hf, he⟩ := hJ R hR
  exact ⟨f, hf, principal_pullback_of_dominates M J (mem_spec_self hX hR) hR'' hd hf he⟩

theorem exists_regular_center_of_blowup_step (hB : BlowupEqNormalizedBlowup.{u}) (hC : CartierAtPoint.{u}) (hS : RegularSubscheme.{u}) (k : Type u) [Field k]
    [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : Scheme.{u}) [IsIntegral Y]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (X C : _) (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W']
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (M2 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W' k K) (g : W ⟶ Y) (g' : W' ⟶ Y) (a a' : Y.IdealSheafData)
    (_hMv : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hXr : IsRegularSpace X) (_hX'r : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X C)) (hRC : IsRegularCenter X C)
    (hOff : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf B)) C)
    (T1 : SchemeBlowupRealization M B X W M1 g a) (T2 : SchemeBlowupRealization M B (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) W' M2 g' a') :
    ∃ π : W' ⟶ W, π ≫ g = g' ∧ ∃ Csh : W.IdealSheafData, (∀ w, M1.idealOfIdealSheaf Csh (M1.stalkSubalgebra w) = C (M1.stalkSubalgebra w)) ∧
      Desingularization.WeakFactorization.IsRegularScheme Csh.subscheme ∧ (Csh.support : Set W) ⊆ g.base ⁻¹' (B.support : Set Y) ∧
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π Csh := by
  classical
  have hRC0 := hRC
  unfold IsRegularCenter at hRC
  obtain ⟨hg, -, hc1, hd1, hm1, hp1, -⟩ := T1
  obtain ⟨hg', -, hc2, hd2, hm2, hp2, -⟩ := T2
  have hspec : ∀ {S : Scheme.{u}} [IsIntegral S] (N : FunctionFieldModel S k K) (x : S),
      N.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.spec (N.stalkSubalgebra x) :=
    fun N x => isLocalRing_stalkSubalgebra k K _ N x
  have hsub1 : M1.spaceOfStalks ⊆ X := by
    rintro _ ⟨w, rfl⟩
    exact hm1 w
  have hN : _root_.Desingularization.LogRegularModels.IsNormalVariety M1.spaceOfStalks :=
    isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k
      (SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) K W M1
      (fun w => (isNormal_of_mem_normalVariety hXv (hm1 w)).2)
  have hCoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M1.spaceOfStalks C :=
    fun A hA hAX => hRC.1 A hA (hAX.trans hsub1)
  set Csh := SectionSubalgebras.idealSheafOfCoherentIdeal M1 hN hCoh with hCsh_def
  have hCsh : ∀ w, M1.idealOfIdealSheaf Csh (M1.stalkSubalgebra w) = C (M1.stalkSubalgebra w) :=
    SectionSubalgebras.idealOfIdealSheaf_idealSheafOfCoherentIdeal M1 hN hCoh
  have hCsh0 : Csh ≠ ⊥ := SectionSubalgebras.idealSheafOfCoherentIdeal_ne_bot M1 hN hCoh
  
  have hpa : ∀ R'' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C,
      R'' ∈ _root_.Desingularization.LogRegularModels.spec R'' →
      ∃ f, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a) R'' =
        _root_.Desingularization.LogRegularModels.spanIn R'' {f} := by
    intro R'' hR'' hs
    unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR''
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR''
    exact principal_pullback_of_dominates_mem M hXv _ hp1 hR hs hd
  
  have hA : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g') :=
    hC k K Y W' M M2 g' a hc2 hd2 (fun w' => hpa _ (hm2 w') (hspec M2 w'))
  obtain ⟨π, hπ⟩ := hg.exists_lift g' hA
  have hc12 : IsCompatible M1 M2 π := compatible_cancel M M1 M2 g π hc1 (by rw [hπ]; exact hc2)
  have hd12 := SectionSubalgebras.dominates_of_isCompatible M1 M2 π hc12
  
  have hE1 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Csh.comap π) := by
    refine hC k K W W' M1 M2 π Csh hc12 hd12 (fun w' => ?_)
    rw [Domination.pullback_eq_spanIn_of_dominates M1 (dominationDeterminesPoint k) (hspec M2 w') (hd12 w'), hCsh]
    exact spanIn_eq_singleton_of_mem_normalizedBlowup hXv (hm2 w')
      (StalkSpecialization.isLocalSubalgebra_stalkSubalgebra M2 w') (hm1 (π w')) (hd12 w')
  
  haveI : IsLocallyNoetherian W := by
    haveI := M1.ft
    exact LocallyOfFiniteType.isLocallyNoetherian M1.s
  obtain ⟨Wb, β, hβ⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf W Csh
  have hsupp : (Csh.support : Set W) ≠ Set.univ := by
    intro h
    apply ModelsOfBirational.genericPoint_not_mem_support hCsh0
    show genericPoint W ∈ (Csh.support : Set W)
    rw [h]
    trivial
  obtain ⟨hWb, U, hU, -, hUiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict W Wb β Csh hβ hsupp
  haveI := hWb
  haveI := hUiso
  haveI : IsProper β := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hβ
  let Mb := ModelsOfBirational.modelOfBirational M1 β U hU
  have hcb : IsCompatible M Mb (β ≫ g) :=
    isCompatible_comp' M M1 Mb g β hc1 (ModelsOfBirational.compat_modelOfBirational M1 β U hU)
  have hdb : ∀ x, _root_.Desingularization.LogRegularModels.Dominates (Mb.stalkSubalgebra x)
      (M.stalkSubalgebra ((β ≫ g) x)) := fun x =>
    SectionSubalgebras.dominates_trans (ModelsOfBirational.dominates_modelOfBirational M1 β U hU x) (hd1 (β x))
  have hBl : ∀ x, Mb.stalkSubalgebra x ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C := by
    intro x
    by_cases hex : ∃ R ∈ X, (1 : K) ∉ C R
    · rw [← hB k K X C hXv hXr hRC0 hex]
      exact blowup_mono hsub1 (by rintro _ ⟨w, rfl⟩; exact hCsh w)
        (ModelsOfBirational.space_modelOfBirational_subset_blowup M1 β U hU (dominationDeterminesPoint k)
          (isLocalRing_stalkSubalgebra k) Csh hβ ⟨x, rfl⟩)
    · simp only [not_exists, not_and, not_not] at hex
      have h1 : (1 : K) ∈ M1.idealOfIdealSheaf Csh (M1.stalkSubalgebra (β x)) := by
        rw [hCsh]
        exact hex _ (hm1 _)
      rw [ModelsOfBirational.stalkSubalgebra_modelOfBirational_eq_of_one_mem M1 β U hU (dominationDeterminesPoint k)
        (isLocalRing_stalkSubalgebra k) Csh hβ x h1]
      have hR : M1.stalkSubalgebra (β x) ∈ X := hm1 _
      have hCR : C (M1.stalkSubalgebra (β x)) ⊆ M1.stalkSubalgebra (β x) := (hRC.2 _ hR).1
      have hadj : Algebra.adjoin k (((M1.stalkSubalgebra (β x)) : Set K) ∪
          (fun f => f / 1) '' C (M1.stalkSubalgebra (β x))) = M1.stalkSubalgebra (β x) := by
        have : ((M1.stalkSubalgebra (β x)) : Set K) ∪ (fun f => f / 1) '' C (M1.stalkSubalgebra (β x)) =
            M1.stalkSubalgebra (β x) := by
          simp only [div_one, Set.image_id']
          exact Set.union_eq_left.mpr hCR
        rw [this, Algebra.adjoin_eq]
      have hnorm : _root_.Desingularization.LogRegularModels.normalization (M1.stalkSubalgebra (β x)) =
          M1.stalkSubalgebra (β x) := by
        unfold _root_.Desingularization.LogRegularModels.normalization
        apply le_antisymm
        · rw [Algebra.adjoin_le_iff]
          intro y hy
          exact (isNormal_of_mem_normalVariety hXv hR).1 y hy
        · intro y hy
          apply Algebra.subset_adjoin
          show _root_.IsIntegral (M1.stalkSubalgebra (β x)) y
          exact isIntegral_algebraMap (x := (⟨y, hy⟩ : M1.stalkSubalgebra (β x)))
      unfold _root_.Desingularization.LogRegularModels.normalizedBlowup
      refine ⟨M1.stalkSubalgebra (β x), hR, 1, hex _ hR, one_ne_zero, _, rfl, ?_, ?_⟩
      · rw [hadj, hnorm]
        exact mem_spec_self hXv hR
      · unfold _root_.Desingularization.LogRegularModels.Dominates
        exact ⟨le_rfl, subset_rfl⟩
  have hE2 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a'.comap (β ≫ g)) :=
    hC k K Y Wb M Mb (β ≫ g) a' hcb hdb (fun x => hp2 _ (hBl x))
  have hE3 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap (β ≫ g)) :=
    hC k K Y Wb M Mb (β ≫ g) a hcb hdb (fun x => hpa _ (hBl x) (hspec Mb x))
  obtain ⟨τ, hτ⟩ := hg'.exists_lift (β ≫ g) hE2
  obtain ⟨ρ, hρ⟩ := hβ.exists_lift π hE1
  have hτπ : τ ≫ π = β := hg.hom_ext hE3 (by rw [Category.assoc, hπ, hτ]) rfl
  let e : Wb ≅ W' :=
    { hom := τ, inv := ρ
      hom_inv_id := hβ.hom_ext_of_isBlowupAlongIdealSheaf hβ (by rw [Category.assoc, hρ, hτπ]) (Category.id_comp β)
      inv_hom_id := hg'.hom_ext_of_isBlowupAlongIdealSheaf hg'
        (by rw [Category.assoc, hτ, ← Category.assoc, hρ, hπ]) (Category.id_comp g') }
  have hblow : Desingularization.Blowup.IsBlowupAlongIdealSheaf π Csh := by
    have h := hβ.iso_hom_comp e.symm
    rwa [show e.symm.hom ≫ β = π from hρ] at h
  
  have hreg : Desingularization.WeakFactorization.IsRegularScheme Csh.subscheme := by
    refine hS k K W M1 Csh ?_
    unfold IsRegularCenter
    refine ⟨fun A hA hAsub => ?_, ?_⟩
    · obtain ⟨T, hT1, hT2, hT3, hT4⟩ := hRC.1 A hA (hAsub.trans hsub1)
      refine ⟨T, hT1, hT2, hT3, fun R hR => ?_⟩
      obtain ⟨w, rfl⟩ := hAsub hR
      rw [hCsh]
      exact hT4 _ hR
    · rintro _ ⟨w, rfl⟩
      have hI : idealAt (M1.stalkSubalgebra w) (M1.idealOfIdealSheaf Csh) = idealAt (M1.stalkSubalgebra w) C := by
        unfold idealAt
        rw [hCsh]
      rw [hI, hCsh]
      exact hRC.2 _ (hm1 w)
  
  have hsuppB : (Csh.support : Set W) ⊆ g.base ⁻¹' (B.support : Set Y) := by
    intro w hw
    by_contra hgw
    have h1 : (1 : K) ∈ M.idealOfIdealSheaf B (M.stalkSubalgebra (g w)) :=
      Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M hgw
    have h2 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf B)
        (M1.stalkSubalgebra w) := by
      rw [Domination.pullback_eq_spanIn_of_dominates M (dominationDeterminesPoint k) (hspec M1 w) (hd1 w)]
      exact AffineCharts.mem_spanIn_of_mem h1
    have h3 : (1 : K) ∈ M1.idealOfIdealSheaf Csh (M1.stalkSubalgebra w) := by
      rw [hCsh]
      exact hOff _ (hm1 w) h2
    exact ModelsOfBirational.not_mem_support_of_one_mem M1 (dominationDeterminesPoint k)
      (isLocalRing_stalkSubalgebra k) Csh w h3 hw
  exact ⟨π, hπ, Csh, hCsh, hreg, hsuppB, hblow⟩

end Desingularization.WeakFactorization.BlowupSteps

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization.SchemeModels

universe u

theorem step_on_schemes : BlowupStepOfSpaceStep.{u} := by
  intro k _ _ K _ _ Y _ M B V₂ X C W W' _ _ M1 M2 g g' a a' _hYr hMv hXv hXr hX'r hPerm hOff T1 T2
  have hRC : IsRegularCenter X C := by
    unfold IsPermissibleCenter at hPerm
    exact hPerm.1
  obtain ⟨π, hπ, Csh, hCsh, hreg, hsupp, hblow⟩ :=
    Desingularization.WeakFactorization.BlowupSteps.exists_regular_center_of_blowup_step
      blowup_eq_normalizedBlowup cartier_at_points subscheme_regular k K Y M B X C W W' M1 M2 g g' a a'
      hMv hXv hXr hX'r hRC hOff T1 T2
  refine ⟨π, hπ, ?_⟩
  unfold IsPermissibleBlowup
  have hc1 : IsCompatible M M1 g := T1.3
  refine ⟨Csh, hreg, hsupp, ?_, hblow⟩
  exact Desingularization.WeakFactorization.BlowupSteps.snc_position_of_permissible_center M M1 g V₂ X C Csh hXv
    T1.5 T1.4 hPerm hCsh

end Desingularization.WeakFactorization.SchemeModels
