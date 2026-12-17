import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.SemistableReduction.SchemeModels.BlowupModelIsoOffCenter
import Desingularization.SemistableReduction.SchemeModels.Domination.NormalizedBlowupModels
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.CoherenceOfIdealSheaves
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.LogResolution.NormalizedBlowupResolution.IntegralClosurePowerPullback
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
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
open AlgebraicGeometry CategoryTheory

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels

universe u

theorem exists_chain_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (l : ℕ) (X : Fin (l + 1) → α), X 0 = a ∧ X (Fin.last l) = b ∧
      ∀ i : Fin l, r (X i.castSucc) (X i.succ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i => i.elim0⟩
  | head hac _ ih =>
    obtain ⟨l, X, hX0, hXl, hX⟩ := ih
    refine ⟨l + 1, Fin.cons _ X, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hXl]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hX0] using hac
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hX j

structure SchemeRealization {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : Scheme.{u}} [IsIntegral Y]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) (X : _root_.Desingularization.LogRegularModels.Model k K) where
  scheme : Scheme.{u}
  [isIntegral : IsIntegral scheme]
  model : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel scheme k K
  toBase : scheme ⟶ Y
  center : Y.IdealSheafData
  schemeTerm : SchemeBlowupRealization M B X scheme model toBase center

attribute [instance] SchemeRealization.isIntegral

theorem schemeTerm_unique (hC : CartierAtPoint.{u}) {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
    {Y : Scheme.{u}} [IsIntegral Y] {M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K} {B : Y.IdealSheafData} {X : _root_.Desingularization.LogRegularModels.Model k K}
    {W₁ W₂ : Scheme.{u}} [IsIntegral W₁] [IsIntegral W₂] {M₁ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W₁ k K} {M₂ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W₂ k K}
    {g₁ : W₁ ⟶ Y} {g₂ : W₂ ⟶ Y} {a₁ a₂ : Y.IdealSheafData}
    (h₁ : SchemeBlowupRealization M B X W₁ M₁ g₁ a₁) (h₂ : SchemeBlowupRealization M B X W₂ M₂ g₂ a₂) :
    ∃ e : W₁ ≅ W₂, e.hom ≫ g₂ = g₁ := by
  have c₁ := hC k K Y W₁ M M₁ g₁ a₂ h₁.compatible h₁.dominates (fun w => h₂.principal _ (h₁.points w))
  have c₂ := hC k K Y W₂ M M₂ g₂ a₁ h₂.compatible h₂.dominates (fun w => h₁.principal _ (h₂.points w))
  obtain ⟨u, hu, -⟩ := h₂.blowup.2 W₁ g₁ c₁
  obtain ⟨v, hv, -⟩ := h₁.blowup.2 W₂ g₂ c₂
  have huv : u ≫ v = 𝟙 W₁ :=
    (h₁.blowup.2 W₁ g₁ h₁.blowup.1).unique (by rw [Category.assoc, hv, hu]) (Category.id_comp g₁)
  have hvu : v ≫ u = 𝟙 W₂ :=
    (h₂.blowup.2 W₂ g₂ h₂.blowup.1).unique (by rw [Category.assoc, hu, hv]) (Category.id_comp g₂)
  exact ⟨⟨u, v, huv, hvu⟩, hu⟩

theorem isStep_of_realizations (hS : SchemeStep.{u}) {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
    {Y : Scheme.{u}} [IsIntegral Y] {M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K} {B : Y.IdealSheafData} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks)
    {X X' : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hX' : _root_.Desingularization.LogRegularModels.IsNormalVariety X') (hz : ZigzagStep M.spaceOfStalks (M.idealOfIdealSheaf B) X X')
    (r : SchemeRealization M B X) (r' : SchemeRealization M B X') : Desingularization.WeakFactorization.IsFactorizationStep r.toBase r'.toBase (B.support : Set Y) := by
  obtain ⟨-, -, hreg, hreg', hup | hdown⟩ := hz
  · obtain ⟨C, hC, hone, hX'eq⟩ := hup
    subst hX'eq
    exact Or.inl (hS k K Y M B X C r.scheme r'.scheme r.model r'.model r.toBase r'.toBase r.center r'.center
      hV hX hreg hreg' hC hone r.schemeTerm r'.schemeTerm)
  · obtain ⟨C, hC, hone, hXeq⟩ := hdown
    subst hXeq
    exact Or.inr (hS k K Y M B X' C r'.scheme r.scheme r'.model r.model r'.toBase r.toBase r'.center r.center
      hV hX' hreg' hreg hC hone r'.schemeTerm r.schemeTerm)

theorem spanIn_eq_spanIn_one {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K}
    (h1 : (1 : K) ∈ T) (hT : T ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R T = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  have hspan : Submodule.span R T = Submodule.span R ({1} : Set K) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro t ht
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨t, hT ht⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr h1)
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [hspan]

theorem schemeTerm_id {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : Scheme.{u}} [IsIntegral Y]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (B : Y.IdealSheafData) : SchemeBlowupRealization M B M.spaceOfStalks Y M (𝟙 Y) ⊤ := by
  have hDDP := Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k
  have hself := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  refine SchemeBlowupRealization.mk (Desingularization.Blowup.isBlowupAlongIdealSheaf_id_top Y) (by simp) ?_
    (fun w => ⟨le_rfl, subset_rfl⟩) (fun w => ⟨w, rfl⟩) ?_ inferInstance
  · intro x a
    erw [Scheme.Hom.stalkMap_id]
    rfl
  · rintro R ⟨y, rfl⟩
    have hy : y ∉ (⊤ : Y.IdealSheafData).support := by
      simp [Scheme.IdealSheafData.support_top, ← SetLike.mem_coe]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Domination.pullback_eq_spanIn_of_dominates M hDDP (hself _ Y M y) ⟨le_rfl, subset_rfl⟩]
    exact spanIn_eq_spanIn_one (Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M hy)
      (ModelsOfBirational.idealOfIdealSheaf_subset_stalkSubalgebra M hDDP hself ⊤ y)

private theorem normalization_stalk_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (x : S)
    (hx : IsIntegrallyClosed (M.stalkSubalgebra x)) :
    _root_.Desingularization.LogRegularModels.normalization (M.stalkSubalgebra x) = M.stalkSubalgebra x := by
  obtain ⟨U, hU, hxU⟩ := Desingularization.SemistableReduction.SchemeModels.AffineCharts.exists_isAffineOpen_mem (S := S) x
  haveI := Desingularization.SemistableReduction.SchemeModels.AffineCharts.isFractionRing_stalkSubalgebra M hU hxU
  unfold _root_.Desingularization.LogRegularModels.normalization
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.stalkSubalgebra x) (K := K)).1 hy
    exact z.2
  · intro y hy
    apply Algebra.subset_adjoin
    show _root_.IsIntegral (M.stalkSubalgebra x) y
    have : y = algebraMap (M.stalkSubalgebra x) K ⟨y, hy⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap

private theorem normalization_spaceOfStalks_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hSSP : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k)
    {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)
    (hic : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) :
    Desingularization.SemistableReduction.SchemeModels.normalization M.spaceOfStalks = M.spaceOfStalks := by
  have hself := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  ext R
  unfold Desingularization.SemistableReduction.SchemeModels.normalization
  constructor
  · rintro ⟨R₀, ⟨x, rfl⟩, hspec, hdom⟩
    rw [normalization_stalk_eq M x (hic x)] at hspec
    rw [Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.eq_of_mem_spec_of_dominates
      hSSP hspec le_rfl hdom]
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨M.stalkSubalgebra x, ⟨x, rfl⟩, ?_, ⟨le_rfl, subset_rfl⟩⟩
    rw [normalization_stalk_eq M x (hic x)]
    exact hself K S M x

theorem space_to_scheme_of_steps (hM : SchemeOfModel.{u}) (hS : SchemeStep.{u}) (hC : CartierAtPoint.{u}) (_hB : BlowupEqNormalizedBlowup.{u}) :
    SpaceToScheme.{u} := by
  intro hWFS k _ _ p _ _ Y f _ _ _ _ hYreg I X φ hI hφ hXreg
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hNVP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hGP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k
  have hCIP := Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties
    hSSP hGP hNVP
  have hDDP := dominationDeterminesPoint k
  have hself := isLocalRing_stalkSubalgebra k
  have hRIC := stalkRegularIntegrallyClosedIff k
  have hVIC := isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hSSP
  letI : Algebra k Y.functionField := (DegreeZeroModels.baseFieldToFunctionField f).toAlgebra
  let M := DegreeZeroModels.modelOfMorphismToSpec f
  have hbl : Desingularization.Blowup.IsBlowupAlongIdealSheaf φ I := hφ
  have hsupp : ((I.support : Set Y)) ≠ Set.univ := by
    intro h
    apply ModelsOfBirational.genericPoint_not_mem_support hI
    show genericPoint Y ∈ (I.support : Set Y)
    rw [h]
    trivial
  obtain ⟨hXint, U, hUd, -, hUiso⟩ := Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict Y X φ I hbl hsupp
  haveI := hXint
  haveI := hUiso
  haveI : IsProper φ := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hbl
  let MX := ModelsOfBirational.modelOfBirational M φ U hUd
  
  have hYR : ∀ y, IsRegularLocalRing (M.stalkSubalgebra y) := fun y => ((hRIC _ Y M y).1).1 (hYreg y)
  have hXR : ∀ x, IsRegularLocalRing (MX.stalkSubalgebra x) := fun x => ((hRIC _ X MX x).1).1 (hXreg x)
  have hYIC : ∀ y, IsIntegrallyClosed (M.stalkSubalgebra y) := fun y => by
    haveI := hYR y
    exact IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hXIC : ∀ x, IsIntegrallyClosed (MX.stalkSubalgebra x) := fun x => by
    haveI := hXR x
    exact IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks := hVIC _ Y M hYIC
  have hVreg : IsRegularSpace M.spaceOfStalks := by
    rintro R ⟨y, rfl⟩
    exact hYR y
  have hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks (M.idealOfIdealSheaf I) :=
    idealOfIdealSheafCoherent k hSSP _ Y M I hI hV
  
  have hspace : MX.spaceOfStalks = blowup M.spaceOfStalks (M.idealOfIdealSheaf I) :=
    subset_antisymm (ModelsOfBirational.space_modelOfBirational_subset_blowup M φ U hUd hDDP hself I hbl)
      (ModelsOfBirational.blowup_subset_space_modelOfBirational M φ U hUd hDDP hself I hbl)
  have hnb : _root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I) =
      normalization (blowup M.spaceOfStalks (M.idealOfIdealSheaf I)) := by
    apply normalizedBlowup_eq_normalizationBlowup k _ M.spaceOfStalks (M.idealOfIdealSheaf I)
    · rintro R ⟨y, rfl⟩
      exact hself _ Y M y
    · rintro R ⟨y, rfl⟩
      obtain ⟨W, hW, hyW⟩ := AffineCharts.exists_isAffineOpen_mem (S := Y) y
      exact ⟨_, ModelsOfBirational.localGenerators_subset M I y ⟨W, hW⟩ hyW,
        ModelsOfBirational.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn M hDDP hself I y ⟨W, hW⟩ hyW⟩
  have hkey : _root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I) =
      MX.spaceOfStalks := by
    rw [hnb, ← hspace, normalization_spaceOfStalks_eq hSSP MX hXIC]
  have hNBreg : IsRegularSpace
      (_root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I)) := by
    rw [hkey]
    rintro R ⟨x, rfl⟩
    exact hXR x
  have hXreal : SchemeBlowupRealization M I
      (_root_.Desingularization.LogRegularModels.normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I)) X MX φ I := by
    refine SchemeBlowupRealization.mk hbl subset_rfl (ModelsOfBirational.compat_modelOfBirational M φ U hUd)
      (ModelsOfBirational.dominates_modelOfBirational M φ U hUd) ?_ ?_ inferInstance
    · intro x
      rw [hkey]
      exact ⟨x, rfl⟩
    · intro R hR
      rw [hkey] at hR
      obtain ⟨x, rfl⟩ := hR
      obtain ⟨t, -, ht0, hspan⟩ := ModelsOfBirational.exists_generator_modelOfBirational M φ U hUd hDDP hself I hbl x
      refine ⟨t, ht0, ?_⟩
      rw [Domination.pullback_eq_spanIn_of_dominates M hDDP (hself _ X MX x)
        (ModelsOfBirational.dominates_modelOfBirational M φ U hUd x)]
      exact hspan
  
  have hZ := hWFS k p _ M.spaceOfStalks (M.idealOfIdealSheaf I) hV hVreg hJ hNBreg
  obtain ⟨l, Xs, h0, hl, hstep⟩ := exists_chain_of_reflTransGen hZ
  have hnode : ∀ i, IsModel M.spaceOfStalks (M.idealOfIdealSheaf I) (Xs i) ∧ IsRegularSpace (Xs i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0]
      exact ⟨⟨M.idealOfIdealSheaf I, hJ, fun R _ h => h, rfl⟩, hNBreg⟩
    · obtain ⟨-, hm, -, hr, -⟩ := hstep j
      exact ⟨hm, hr⟩
  have hnorm : ∀ i, _root_.Desingularization.LogRegularModels.IsNormalVariety (Xs i) := by
    intro i
    obtain ⟨Ji, hJi, -, hXi⟩ := (hnode i).1
    rw [hXi]
    exact (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
      hSSP hNVP hCIP (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant k) hGP hV hJi).1
  have hreal : ∀ i, Nonempty (SchemeRealization M I (Xs i)) := by
    intro i
    obtain ⟨⟨Ji, hJi, hone, hXi⟩, hreg⟩ := hnode i
    rw [hXi] at hreg ⊢
    obtain ⟨W, hW, M1, g, a, h⟩ := hM k _ Y M I Ji hYreg hI hV hJi hone hreg
    haveI := hW
    exact ⟨SchemeRealization.mk W M1 g a h⟩
  let r : ∀ i, SchemeRealization M I (Xs i) := fun i => (hreal i).some
  refine ⟨l, fun i => (r i).scheme, fun i => (r i).toBase, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨inferInstance, ?_, (r i).center, (r i).schemeTerm.support, (r i).schemeTerm.blowup⟩
    intro w
    exact ((hRIC _ _ (r i).model w).1).2 ((hnode i).2 _ ((r i).schemeTerm.points w))
  · have h0' : SchemeBlowupRealization M I (Xs 0) X MX φ I := by
      rw [h0]
      exact hXreal
    obtain ⟨e, he⟩ := schemeTerm_unique hC h0' (r 0).schemeTerm
    refine ⟨e.symm, ?_⟩
    rw [← he, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · have hid : SchemeBlowupRealization M I (Xs (Fin.last l)) Y M (𝟙 Y) ⊤ := by
      rw [hl]
      exact schemeTerm_id M I
    obtain ⟨e, he⟩ := schemeTerm_unique hC (r (Fin.last l)).schemeTerm hid
    rw [Category.comp_id] at he
    show IsIso (r (Fin.last l)).toBase
    rw [← he]
    infer_instance
  · intro i
    exact isStep_of_realizations hS hV (hnorm _) (hnorm _) (hstep i) (r _) (r _)

end Desingularization.WeakFactorization.SchemeModels
