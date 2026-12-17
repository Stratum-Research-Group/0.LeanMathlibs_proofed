import Desingularization.WeakFactorization.SchemeModels.BoundaryIdealSheaves
import Desingularization.WeakFactorization.SchemeModels.SncZigzagSteps
import Desingularization.WeakFactorization.SchemeModels.SchemeRealization
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization.SchemeModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pull_congr {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : _root_.Desingularization.LogRegularModels.pullback W J = _root_.Desingularization.LogRegularModels.pullback W J' := by
  funext R'
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rwa [← h R hR]⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rwa [h R hR]⟩

theorem isIdeal_congr {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (h : ∀ R ∈ W, J R = J' R) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J' := by
  intro A hA hAW
  obtain ⟨S, hSfin, hSA, hne, hJS⟩ := hJ A hA hAW
  exact ⟨S, hSfin, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hJS R hR)⟩

theorem span_mul_subset_span {R : Subalgebra k K} {D T : Set K} (hD : D ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.spanIn R T, ∃ b ∈ D, f = a * b} ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  refine (Submodule.span_le.mpr ?_) hx
  rintro f ⟨a, ha, b, hb, rfl⟩
  have hmul : a * b = (⟨b, hD hb⟩ : R) • a := by
    rw [mul_comm]; rfl
  rw [SetLike.mem_coe, hmul]
  exact Submodule.smul_mem _ _ ha

end

theorem genericPoint_mem_of_snc_complement {Y : Scheme.{u}} [IsIntegral Y] {V : Y.Opens}
    (h : Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement Y V) : genericPoint Y ∈ V := by
  obtain ⟨_, m, z, S, -, hdim, hV⟩ := h (genericPoint Y)
  have hm : m = 0 := by
    have h0 : ringKrullDim Y.functionField = 0 := ringKrullDim_eq_zero_of_field _
    have h2 : ((m : ℕ∞) : WithBot ℕ∞) = 0 := hdim.symm.trans h0
    exact_mod_cast h2
  subst hm
  have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
  subst hS
  rw [hV (genericPoint Y) (specializes_refl _), Finset.prod_empty, map_one]
  exact isUnit_one

theorem support_mul_boundary_sheaf {Y : Scheme.{u}} (I : Y.IdealSheafData) (V₂ : Y.Opens) :
    ((I * complementIdealSheaf V₂).support : Set Y) = (I.support : Set Y) ∪ (V₂ : Set Y)ᶜ := by
  rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
  congr 1

end Desingularization.WeakFactorization.SchemeModels

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.WeakFactorization.SchemeModels

universe u

theorem isStepWithBoundary_of_zigzag_step (hS : BlowupStepOfSpaceStep.{u}) {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
    {Y : Scheme.{u}} [IsIntegral Y] {M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K} {B : Y.IdealSheafData} {V₂ : Y.Opens} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : ∀ y, IsRegularLocalRing (Y.presheaf.stalk y)) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks)
    (hπ : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf B) = _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks π) {X X' : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hX' : _root_.Desingularization.LogRegularModels.IsNormalVariety X')
    (hz : ZigzagStepWithBoundary M.spaceOfStalks π (M.idealOfIdealSheaf (complementIdealSheaf V₂)) X X') (r : SchemeRealization M B X) (r' : SchemeRealization M B X') :
    Desingularization.WeakFactorization.IsFactorizationStepWithBoundary r.toBase r'.toBase (B.support : Set Y) V₂ := by
  obtain ⟨-, -, hXr, hX'r, hC | hC⟩ := hz
  · obtain ⟨C, hperm, hone, rfl⟩ := hC
    left
    exact hS k K Y M B V₂ X C r.scheme r'.scheme r.model r'.model r.toBase r'.toBase r.center r'.center
      hY hV hX hXr hX'r hperm (by rw [hπ]; exact hone) r.schemeTerm r'.schemeTerm
  · obtain ⟨C, hperm, hone, rfl⟩ := hC
    right
    exact hS k K Y M B V₂ X' C r'.scheme r.scheme r'.model r.model r'.toBase r.toBase r'.center r.center
      hY hV hX' hX'r hXr hperm (by rw [hπ]; exact hone) r'.schemeTerm r.schemeTerm

def SpacesToSchemesReduction : Prop := SncBoundaryOnSpace.{u} → SncPullbackBoundaryOnModel.{u} → ZigzagStepSnc.{u} → SncComplementOfSnc.{u} → BlowupStepOfSpaceStep.{u} → IdealOfMul.{u} →
  SchemeOfModel.{u} → CartierAtPoint.{u} → Desingularization.WeakFactorization.SchemesOfSpacesWithBoundary.{u}

theorem spaces_to_schemes_reduction : SpacesToSchemesReduction.{u} := by
  open Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra in
  (intro hSB hSP hZS hSC hBS hIM hSM hCA hWF k _ _ p _ _ Y f _ _ _ _ hYreg V₂ hV₂ I X φ hI hφ hXreg hXV
   letI : Algebra k Y.functionField := (DegreeZeroModels.baseFieldToFunctionField f).toAlgebra
   haveI : PerfectBaseField k := ⟨inferInstance⟩
   haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
   haveI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated f
   let M := DegreeZeroModels.modelOfMorphismToSpec f
   have hSRI := stalkRegularIntegrallyClosedIff k
   have hICR := isIntegrallyClosed_of_isRegular k
   have hSSP := subalgebraSpectrumProperties k
   have hYr : ∀ y : Y, IsRegularLocalRing (M.stalkSubalgebra y) := fun y => ((hSRI _ Y M y).1).mp (hYreg y)
   have hYic : ∀ y : Y, IsIntegrallyClosed (M.stalkSubalgebra y) := fun y => hICR _ Y M y (hYr y)
   have hV : IsNormalVariety M.spaceOfStalks :=
     isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hSSP _ Y M hYic
   have hYR : IsRegularSpace M.spaceOfStalks := by
     rintro R ⟨y, rfl⟩
     exact hYr y
   have hBsupp : ((I * complementIdealSheaf V₂).support : Set Y) = (I.support : Set Y) ∪ (V₂ : Set Y)ᶜ :=
     support_mul_boundary_sheaf I V₂
   rw [← hBsupp]
   set B := I * complementIdealSheaf V₂ with hBdef
   have hgen : genericPoint Y ∈ V₂ := genericPoint_mem_of_snc_complement hV₂
   have hgenI : genericPoint Y ∉ I.support := ModelsOfBirational.genericPoint_not_mem_support hI
   have hBne : B ≠ ⊥ := by
     intro h
     have hmem : genericPoint Y ∈ (B.support : Set Y) := by
       rw [h, Scheme.IdealSheafData.support_bot]
       trivial
     rw [hBsupp] at hmem
     rcases hmem with h1 | h1
     · exact hgenI h1
     · exact h1 hgen
   obtain ⟨hDcoh, hDrnc, hDpr⟩ := hSB k Y.functionField Y M V₂ hYreg hV hV₂
   have hmul := hIM k Y.functionField Y M I (complementIdealSheaf V₂)
   have hCoh := idealOfIdealSheafCoherent k hSSP Y.functionField Y M
   have hBcoh : IsCoherentIdeal M.spaceOfStalks (M.idealOfIdealSheaf B) := hCoh B hBne hV
   have hIcoh : IsCoherentIdeal M.spaceOfStalks (M.idealOfIdealSheaf I) := hCoh I hI hV
   have hπcoh := isIdeal_congr hBcoh hmul
   have hπ := pull_congr hmul

   have hφB : Desingularization.Blowup.IsBlowupAlongIdealSheaf φ I := hφ
   have hsupp_ne : (I.support : Set Y) ≠ Set.univ := fun h => hgenI (by
     have hu := Set.mem_univ (genericPoint Y)
     rw [← h] at hu
     exact hu)
   obtain ⟨hXint, U0, hU0, -, hiso⟩ :=
     Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict Y X φ I hφB hsupp_ne
   haveI := hXint
   haveI := hiso
   haveI : IsProper φ := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hφB
   let MX := ModelsOfBirational.modelOfBirational M φ U0 hU0
   have hDDP : DominationDeterminesPoint k := dominated_point_unique k (eq_of_dominated_by_valuationRing k)
   have hSMS : StalkSubalgebraMemSpecSelf k := isLocalRing_stalkSubalgebra k
   have hsub1 := ModelsOfBirational.blowup_subset_space_modelOfBirational M φ U0 hU0 hDDP hSMS I hφB
   have hsub2 := ModelsOfBirational.space_modelOfBirational_subset_blowup M φ U0 hU0 hDDP hSMS I hφB
   have hXr : ∀ x : X, IsRegularLocalRing (MX.stalkSubalgebra x) := fun x => ((hSRI _ X MX x).1).mp (hXreg x)
   have hXic : ∀ x : X, IsIntegrallyClosed (MX.stalkSubalgebra x) := fun x => hICR _ X MX x (hXr x)
   have hnorm : ∀ x : X, normalization (MX.stalkSubalgebra x) = MX.stalkSubalgebra x := by
     intro x
     apply le_antisymm
     · apply Algebra.adjoin_le
       intro z hz
       exact Normalization.mem_of_isIntegral_of_isIntegrallyClosed
         (Normalization.spansFractionField_stalkSubalgebra MX x) (hXic x) z hz
     · exact NormalizedBlowupEqNormalizationBlowup.le_normalize _
   have hNB : normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I) = MX.spaceOfStalks := by
     rw [normalizedBlowup_eq_normalizationBlowup k _ _ _ ?_ ?_]
     · apply Set.Subset.antisymm
       · rintro R' ⟨R, hR, hR'spec, hdom⟩
         obtain ⟨x, rfl⟩ := hsub1 hR
         rw [hnorm x] at hR'spec
         exact ⟨x, (ModelsOfBirational.eq_of_mem_spec_of_dominates
           (Normalization.isLocalSubalgebra_stalkSubalgebra MX x) hR'spec hdom).symm⟩
       · rintro R ⟨x, rfl⟩
         refine ⟨MX.stalkSubalgebra x, hsub2 ⟨x, rfl⟩, ?_, le_rfl, subset_rfl⟩
         rw [hnorm x]
         exact hSMS _ X MX x
     · rintro R ⟨y, rfl⟩
       exact hSMS _ Y M y
     · intro R hR
       exact ⟨_, ValuationCenters.idl_subset hV hIcoh hR, (ValuationCenters.spanIn_idl_eq hV hIcoh hR).symm⟩
   have hprinc := ((ChartProperties.normalizedBlowupChartDescription k).var hV hIcoh).2.2.1
   have hcompat := ModelsOfBirational.compat_modelOfBirational M φ U0 hU0
   have rX : SchemeBlowupRealization M B (normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I)) X MX φ I := by
     refine ⟨hφB, ?_, hcompat, SectionSubalgebras.dominates_of_isCompatible M MX φ hcompat, ?_, ?_, inferInstance⟩
     · intro y hy
       rw [hBsupp]
       exact Or.inl hy
     · intro w
       rw [hNB]
       exact ⟨w, rfl⟩
     · intro R hR
       obtain ⟨g, hg⟩ := hprinc R hR
       refine ⟨g, ?_, hg⟩
       rintro rfl
       obtain ⟨R₀, hR₀, j, hj, hj0, -, -, -, hdom⟩ := hR
       have hjm : j ∈ pullback M.spaceOfStalks (M.idealOfIdealSheaf I) R :=
         Submodule.subset_span ⟨R₀, hR₀, hdom, hj⟩
       rw [hg] at hjm
       have hjm' : j ∈ (Submodule.span R ({0} : Set Y.functionField) : Set Y.functionField) := hjm
       rw [Submodule.span_singleton_eq_bot.mpr rfl] at hjm'
       exact hj0 ((Submodule.mem_bot _).mp hjm')
   have hNBreg : IsRegularSpace (normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I)) := by
     rw [hNB]
     rintro R ⟨x, rfl⟩
     exact hXr x
   have hXrnc := hSP k _ Y M B _ X MX φ I V₂ hYreg hV rX hXV
   have hNBrnc : ∀ R ∈ normalizedBlowup M.spaceOfStalks (M.idealOfIdealSheaf I),
       IsRegularWithNormalCrossings (pullback M.spaceOfStalks (M.idealOfIdealSheaf (complementIdealSheaf V₂))) R := by
     rw [hNB]
     rintro R ⟨x, rfl⟩
     exact hXrnc x

   have hrt := hWF k p Y.functionField M.spaceOfStalks (M.idealOfIdealSheaf I)
     (M.idealOfIdealSheaf (complementIdealSheaf V₂)) hV hYR hIcoh hDcoh hDrnc hDpr hNBreg hNBrnc
   have hIone : LogResolution.RegularSystemMonomials.OneMemOfOneMem M.spaceOfStalks
       (mulIdeal (M.idealOfIdealSheaf I) (M.idealOfIdealSheaf (complementIdealSheaf V₂))) (M.idealOfIdealSheaf I) := by
     intro R hR h1
     have h1' : (1 : Y.functionField) ∈ Submodule.span R {f | ∃ a ∈ M.idealOfIdealSheaf I R,
         ∃ b ∈ M.idealOfIdealSheaf (complementIdealSheaf V₂) R, f = a * b} := h1
     have hsub : {f | ∃ a ∈ M.idealOfIdealSheaf I R, ∃ b ∈ M.idealOfIdealSheaf (complementIdealSheaf V₂) R, f = a * b} ⊆
         {f | ∃ a ∈ spanIn R (M.idealOfIdealSheaf I R), ∃ b ∈ M.idealOfIdealSheaf (complementIdealSheaf V₂) R, f = a * b} := by
       rintro f ⟨a, ha, b, hb, rfl⟩
       exact ⟨a, by rw [ValuationCenters.spanIn_idl_eq hV hIcoh hR]; exact ha, b, hb, rfl⟩
     rw [← ValuationCenters.spanIn_idl_eq hV hIcoh hR]
     exact span_mul_subset_span (ValuationCenters.idl_subset hV hDcoh hR) (Submodule.span_mono hsub h1')
   obtain ⟨l, Xc, h0, hlast, hsteps⟩ := exists_chain_of_reflTransGen hrt
   have hmodi : ∀ i : Fin (l + 1), IsModel M.spaceOfStalks
       (mulIdeal (M.idealOfIdealSheaf I) (M.idealOfIdealSheaf (complementIdealSheaf V₂))) (Xc i) ∧
       IsRegularSpace (Xc i) := by
     intro i
     induction i using Fin.cases with
     | zero => rw [h0]; exact ⟨⟨_, hIcoh, hIone, rfl⟩, hNBreg⟩
     | succ j =>
       obtain ⟨-, hm, -, hr, -⟩ := hsteps j
       exact ⟨hm, hr⟩
   have hrnc : ∀ i : Fin (l + 1), ∀ R ∈ Xc i,
       IsRegularWithNormalCrossings (pullback M.spaceOfStalks (M.idealOfIdealSheaf (complementIdealSheaf V₂))) R := by
     intro i
     induction i using Fin.induction with
     | zero => rw [h0]; exact hNBrnc
     | succ j ih =>
       exact (hZS k _ M.spaceOfStalks _ _ (Xc j.castSucc) (Xc j.succ) hV hYR hπcoh hDcoh hDpr (hsteps j)).mp ih
   have hreal : ∀ i : Fin (l + 1), Nonempty (SchemeRealization M B (Xc i)) := by
     intro i
     obtain ⟨⟨J, hJcoh, hJone, hJeq⟩, hreg'⟩ := hmodi i
     have hJone' : LogResolution.RegularSystemMonomials.OneMemOfOneMem M.spaceOfStalks (M.idealOfIdealSheaf B) J :=
       fun R hR h1 => hJone R hR (by rw [← hmul R hR]; exact h1)
     rw [hJeq] at hreg' ⊢
     obtain ⟨W, hW, M1, g, a, hr⟩ := hSM k _ Y M B J hYreg hBne hV hJcoh hJone' hreg'
     exact ⟨⟨W, M1, g, a, hr⟩⟩
   let r : ∀ i : Fin (l + 1), SchemeRealization M B (Xc i) := fun i => (hreal i).some
   have rX0 : SchemeBlowupRealization M B (Xc 0) X MX φ I := by
     rw [h0]
     exact rX
   have rYl : SchemeBlowupRealization M B (Xc (Fin.last l)) Y M (𝟙 Y) ⊤ := by
     rw [hlast]
     exact schemeTerm_id M B
   refine ⟨l, fun i => (r i).scheme, fun i => (r i).toBase, fun i => ?_, ?_, ?_, fun i => ?_⟩
   · obtain ⟨hbl, hsup, -, -, hmem, -, -⟩ := (r i).schemeTerm
     refine ⟨inferInstance, ?_, hSC k _ Y M B (Xc i) _ (r i).model (r i).toBase (r i).center V₂ hYreg hV
       (r i).schemeTerm (hrnc i), (r i).center, hsup, hbl⟩
     intro w
     exact ((hSRI _ _ (r i).model w).1).mpr ((hmodi i).2 _ (hmem w))
   · exact schemeTerm_unique hCA (r 0).schemeTerm rX0
   · obtain ⟨e, he⟩ := schemeTerm_unique hCA (r (Fin.last l)).schemeTerm rYl
     show IsIso (r (Fin.last l)).toBase
     rw [← he, Category.comp_id]
     infer_instance
   · have hn1 := (isVariety_and_over_of_isModel hV (hmodi i.castSucc).1).1
     have hn2 := (isVariety_and_over_of_isModel hV (hmodi i.succ).1).1
     exact isStepWithBoundary_of_zigzag_step hBS hYreg hV hπ hn1 hn2 (hsteps i) (r i.castSucc) (r i.succ))

end Desingularization.WeakFactorization.SchemeModels
