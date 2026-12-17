import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.NormalizationConductor
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.IdealSheaf.NormalizedBlowupChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.AffineSectionsSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.NormalizationModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.BlowupModelSpace
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.DominatedPointUnique
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.NormalizedBlowupCoherentIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.SpecBlowupChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.BlowupChartLocalToGlobal
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupMembership
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationGenerators
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter
open Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups Desingularization.SingleBlowup Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem stalkSubalgebra_genericPoint_eq_top {S : Scheme.{u}} [IsIntegral S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) : N.stalkSubalgebra (genericPoint S) = ⊤ :=
  eq_top_iff.2 fun r _ => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_genericPoint N r

theorem eq_top_of_nonUnits_subset {R : Subalgebra k K} (hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField R) (h : Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.nonUnits (⊤ : Subalgebra k K)) : R = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF z
  have hu : Desingularization.LogRegularModels.IsUnitIn R b := by
    by_contra hn
    obtain ⟨-, hn'⟩ := h ⟨hb, hn⟩
    exact hn' ⟨trivial, hb0, trivial⟩
  rw [div_eq_mul_inv]
  exact R.mul_mem ha hu.2.2

theorem map_genericPoint_eq {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k K) (ν : Zn ⟶ Z)
    (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) : ν (genericPoint Zn) = genericPoint Z := by
  have hd := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.dominates_of_compatible M Mn ν hC (genericPoint Zn)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.stalkSubalgebra_genericPoint_eq_top Mn] at hd
  have h1 : M.stalkSubalgebra (ν (genericPoint Zn)) = ⊤ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.eq_top_of_nonUnits_subset (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.spansFractionField_stalkSubalgebra M.toModelOfFunctionField _) hd.2
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.PullbackIdeal.stalkSubalgebra_injective M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.localRingMemSpec k) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.dominatedPointUnique k) (h1.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.stalkSubalgebra_genericPoint_eq_top M).symm)

variable {O' : Type u} [CommRing O']

noncomputable def baseRingToSections {Z : Scheme.{u}} (pz : Z ⟶ Spec (CommRingCat.of O')) (U : Z.Opens) : O' →+* Γ(Z, U) :=
  (pz.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom

theorem sectionsToField_baseRingToSections {Z : Scheme.{u}} [IsIntegral Z] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (pz : Z ⟶ Spec (CommRingCat.of O')) (U : Z.Opens)
    (hη : genericPoint Z ∈ U) (y : O') : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseRingToSections pz U y) = M.baseFunction pz y := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseRingToSections, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField.baseFunction]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem baseFunction_mem_sectionsSubalgebra {Z : Scheme.{u}} [IsIntegral Z] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (pz : Z ⟶ Spec (CommRingCat.of O')) (U : Z.Opens)
    (hη : genericPoint Z ∈ U) (y : O') : M.baseFunction pz y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseRingToSections pz U y, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsToField_baseRingToSections M pz U hη y⟩

theorem isUnitIn_baseFunction_iff {Z : Scheme.{u}} [IsIntegral Z] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (pz : Z ⟶ Spec (CommRingCat.of O')) (x : Z) (y : O') :
    Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (M.baseFunction pz y) ↔ y ∉ (pz x).asIdeal := by
  have e : M.baseFunction pz y = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x ((Z.presheaf.germ ⊤ x (show x ∈ (⊤ : Z.Opens) from trivial)).hom
      (pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom y))) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M x ⊤ (show x ∈ (⊤ : Z.Opens) from trivial)]; rfl
  rw [e, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isUnitIn_stalkToField_iff, ← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top]
  show pz x ∈ (Spec (CommRingCat.of O')).basicOpen _ ↔ _
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem not_mem_asIdeal_iff_ne_closedPoint [IsDomain O'] [IsDiscreteValuationRing O'] {ϖ' : O'} (hϖ : Irreducible ϖ')
    (p : PrimeSpectrum O') : ϖ' ∉ p.asIdeal ↔ p ≠ IsLocalRing.closedPoint O' := by
  constructor
  · rintro h rfl
    exact h ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
  · intro hp hmem
    have hne : p.asIdeal ≠ ⊥ := fun h => hϖ.ne_zero (by rw [h] at hmem; exact hmem)
    have hmax : p.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal p.isPrime hne
    exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax))

theorem isUnitIn_baseFunction_iff_ne_closedPoint [IsDomain O'] [IsDiscreteValuationRing O'] {Z : Scheme.{u}} [IsIntegral Z] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K)
    (pz : Z ⟶ Spec (CommRingCat.of O')) {ϖ' : O'} (hϖ : Irreducible ϖ') (x : Z) :
    Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (M.baseFunction pz ϖ') ↔ pz x ≠ IsLocalRing.closedPoint O' :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isUnitIn_baseFunction_iff M pz x ϖ').trans (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.not_mem_asIdeal_iff_ne_closedPoint hϖ _)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_sectionsSubalgebra_of_forall_mem_stalkSubalgebra {S : Scheme.{u}} [IsIntegral S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) {z : K} (h : ∀ x ∈ U, z ∈ N.stalkSubalgebra x) : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη := by
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_of_forall_mem_spanIn N hU hη (T := {1}) (r := z) (fun x hx =>
    Submodule.mem_span_singleton.2 ⟨⟨z, h x hx⟩, by simp [Subalgebra.smul_def]⟩)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  rw [← ha]
  show (a : K) * 1 ∈ _
  rw [mul_one]; exact a.2

theorem mem_stalkSubalgebra_of_isIntegral {S : Scheme.{u}} [IsIntegral S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (hnc : ∀ x, IsIntegrallyClosed (N.stalkSubalgebra x)) (x : S)
    {z : K} (hz : IsIntegral (N.stalkSubalgebra x) z) : z ∈ N.stalkSubalgebra x :=
  Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.spansFractionField_stalkSubalgebra N.toModelOfFunctionField x) (hnc x) z hz

theorem isNormal_sectionsSubalgebra {S : Scheme.{u}} [IsIntegral S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (hnc : ∀ x, IsIntegrallyClosed (N.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη) := fun _ hz =>
  Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_sectionsSubalgebra_of_forall_mem_stalkSubalgebra N hU hη fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_stalkSubalgebra_of_isIntegral N hnc x (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isIntegral_mono (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra_le_stalkSubalgebra N hx) hz)

theorem isNoetherianRing_sectionsSubalgebra {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (U : S.affineOpens)
    (hη : genericPoint S ∈ (U : S.Opens)) : IsNoetherianRing (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη) := by
  haveI : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian U
  exact isNoetherianRing_of_ringEquiv Γ(S, U) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra N U hη)

theorem exists_finite_generators_ideal {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [Desingularization.PerfectBaseField k] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (I : S.IdealSheafData)
    (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) :
    ∃ c : Set K, c.Finite ∧ c ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη ∧
      Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField N (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens)))) = Desingularization.LogRegularModels.spanIn (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη) c ∧
      ∀ x ∈ (U : S.Opens), N.toIdealSheaf I (N.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (N.stalkSubalgebra x) c := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isNoetherianRing_sectionsSubalgebra N U hη
  have hS0 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField N (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens))) ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη := by
    rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  obtain ⟨T, hTS, hTf, hTe⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).fin_span inferInstance hS0
  refine ⟨T, hTf, hTS.trans hS0, hTe.symm, fun x hx => ?_⟩
  have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη ≤ N.stalkSubalgebra x := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra_le_stalkSubalgebra N hx
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.idealEqSpanAffineSections k S N I U hη x hx, ← Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hle, ← hTe, Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hle]

variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k K) (ν : Zn ⟶ Z)

theorem genericPoint_mem_preimage (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) {U : Z.Opens} (hη : genericPoint Z ∈ U) : genericPoint Zn ∈ ν ⁻¹ᵁ U := by
  show ν (genericPoint Zn) ∈ U
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.map_genericPoint_eq M Mn ν hC]; exact hη

theorem sectionsToField_app_eq (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) {U : Z.Opens} (hη : genericPoint Z ∈ U) (hη' : genericPoint Zn ∈ ν ⁻¹ᵁ U) (g : Γ(Z, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField Mn (ν ⁻¹ᵁ U) hη' ((ν.app U).hom g) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη g := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ Mn (genericPoint Zn) (ν ⁻¹ᵁ U) hη']
  have e := Scheme.Hom.germ_stalkMap_apply ν U (genericPoint Zn) hη' g
  erw [← e, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_stalkMap M Mn ν hC, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ]

theorem mem_normalization_of_mem_sectionsSubalgebra_preimage [IsFinite ν] (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) {U : Z.Opens} (hU : IsAffineOpen U) (hη : genericPoint Z ∈ U)
    (hη' : genericPoint Zn ∈ ν ⁻¹ᵁ U) {z : K} (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra Mn (ν ⁻¹ᵁ U) hη') : z ∈ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨p, hpm, hp⟩ := (ν.finite_app U hU).to_isIntegral b
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη).toAlgebra
  have hi : IsIntegral Γ(Z, U) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField Mn (ν ⁻¹ᵁ U) hη' b) := by
    refine ⟨p, hpm, ?_⟩
    have e : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField Mn (ν ⁻¹ᵁ U) hη').comp (ν.app U).hom = algebraMap Γ(Z, U) K :=
      RingHom.ext fun g => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsToField_app_eq M Mn ν hC hη hη' g
    rw [← e, ← Polynomial.hom_eval₂, hp, map_zero]
  letI : Algebra Γ(Z, U) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) :=
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη).codRestrict (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη).toSubring
      fun a => show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη).toSubring from ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(Z, U) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 hi.tower_top

theorem normalization_sectionsSubalgebra_eq_preimage [IsFinite ν] (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) (hnc : ∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) {U : Z.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint Z ∈ U) (hη' : genericPoint Zn ∈ ν ⁻¹ᵁ U) :
    Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra Mn (ν ⁻¹ᵁ U) hη' := by
  refine le_antisymm (fun z hz => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_sectionsSubalgebra_of_forall_mem_stalkSubalgebra Mn (hU.preimage ν) hη' fun x' hx' => ?_)
    (fun _ hz => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_normalization_of_mem_sectionsSubalgebra_preimage M Mn ν hC hU hη hη' hz)
  have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη ≤ Mn.stalkSubalgebra x' :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra_le_stalkSubalgebra M (show ν x' ∈ U from hx')).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.dominates_of_compatible M Mn ν hC x').1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le hle (fun w hw => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_stalkSubalgebra_of_isIntegral Mn hnc x' hw) hz

variable {O' : Type u} [CommRing O']

theorem exists_fg_subalgebra_localization_sectionsSubalgebra (κ : k →+* O') (pz : Z ⟶ Spec (CommRingCat.of O')) [LocallyOfFiniteType pz] (heft : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ)
    (hkc : ∀ c : k, M.baseFunction pz (κ c) = algebraMap k K c) {U : Z.Opens} (hU : IsAffineOpen U) (hne : genericPoint Z ∈ U) :
    ∃ A₀ : Subalgebra k K, A₀ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hne ∧ A₀.FG ∧
      ∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hne, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hne) b ∧ a * b = c := by
  have hft := pz.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of O'))) hU (show U ≤ pz ⁻¹ᵁ ⊤ from le_top)
  set β : O' →+* Γ(Z, U) := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseRingToSections pz U with hβ
  have hβft : β.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom y, by simp⟩)
  have hρβ : ∀ y, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β y) = M.baseFunction pz y := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsToField_baseRingToSections M pz U hne
  set A := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hne
  letI aβ : Algebra O' Γ(Z, U) := β.toAlgebra
  obtain ⟨t₁, ht₁⟩ := (show Algebra.FiniteType O' Γ(Z, U) from hβft).out
  obtain ⟨t, ht⟩ := heft
  classical
  let A₀ : Subalgebra k K := Algebra.adjoin k
    ((t₁.image (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne) ∪ t.image fun y => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β y) : Finset K) : Set K)
  have hfg : A₀.FG := ⟨_, rfl⟩
  have hle : A₀ ≤ A := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨a, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨_, rfl⟩
  have hcl : ∀ z ∈ Subring.closure (Set.range κ ∪ (t : Set O')), Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β z) ∈ A₀ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, rfl⟩ | hx
      · rw [hρβ, hkc]; exact A₀.algebraMap_mem c
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    | zero => rw [map_zero, map_zero]; exact A₀.zero_mem
    | one => rw [map_one, map_one]; exact A₀.one_mem
    | add x y _ _ hx hy => rw [map_add, map_add]; exact A₀.add_mem hx hy
    | neg x _ hx => rw [map_neg, map_neg]; exact A₀.neg_mem hx
    | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact A₀.mul_mem hx hy
  have hone : Desingularization.LogRegularModels.IsUnitIn A (1 : K) := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hloc0 : ∀ a : Γ(Z, U), ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne a * b = c := by
    intro a
    have ha : a ∈ Algebra.adjoin O' (t₁ : Set Γ(Z, U)) := ht₁ ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))),
        1, A₀.one_mem, hone, mul_one _⟩
    | algebraMap y =>
      obtain ⟨a', ha', b', hb', hu, hyb⟩ := ht y
      refine ⟨_, hcl a' ha', _, hcl b' hb', ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := hu
        have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β u) * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β ↑u⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
        refine ⟨⟨_, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
        rw [← eq_inv_of_mul_eq_one_right h1]
        exact ⟨_, rfl⟩
      · show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β y) * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β b') = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hne (β a')
        rw [← map_mul, ← map_mul, hyb]
    | add x y _ _ hx hy =>
      obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
      obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
      refine ⟨c1 * b2 + c2 * b1, A₀.add_mem (A₀.mul_mem hc1 hb2) (A₀.mul_mem hc2 hb1), b1 * b2, A₀.mul_mem hb1 hb2,
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
      rw [map_add, ← h1, ← h2]; ring
    | mul x y _ _ hx hy =>
      obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
      obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
      refine ⟨c1 * c2, A₀.mul_mem hc1 hc2, b1 * b2, A₀.mul_mem hb1 hb2, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
      rw [map_mul, ← h1, ← h2]; ring
  refine ⟨A₀, hle, hfg, ?_⟩
  rintro _ ⟨a, rfl⟩; exact hloc0 a

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def principalIdeal (g : K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => Desingularization.LogRegularModels.spanIn R {g}

def principalPowMulIntegralClosurePow (g : K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (s d : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalIdeal g) s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J d))

theorem pow_span_subset {A : Subalgebra k K} {S : Set K} (hS : S ⊆ A) (n : ℕ) :
    ((Submodule.span A S ^ n : Submodule A K) : Set K) ⊆ A := by
  have h1 : Submodule.span A S ≤ 1 :=
    Submodule.span_le.2 fun z hz => Submodule.mem_one.2 ⟨⟨z, hS hz⟩, rfl⟩
  have hle : ∀ n : ℕ, Submodule.span A S ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by rw [one_mul])
  intro z hz
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (hle n hz)
  exact y.2

theorem integralClosurePowSpan_subset_of_isNormal [Desingularization.PerfectBaseField k] {A : Subalgebra k K} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal A) {S : Set K} (hS : S ⊆ A) (d : ℕ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A S d ⊆ A := fun _ hz => ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).sub hN (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.pow_span_subset hS d) hz).1

theorem powSpanMulIntegralClosure_subset [Desingularization.PerfectBaseField k] {A : Subalgebra k K} (hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal A) {S c : Set K} (hS : S ⊆ A) (hc : c ⊆ A) (s d : ℕ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure A A c S s d ⊆ A := by
  rintro _ ⟨x, hx, h, hh, rfl⟩
  exact A.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.pow_span_subset hc s hx) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.integralClosurePowSpan_subset_of_isNormal hN hS d hh)

theorem pow_mul_pow_pow_mem_powSpanMulIntegralClosure [Desingularization.PerfectBaseField k] {O A : Subalgebra k K} {S : Set K} {g : K} {n : ℕ}
    (hgn : g ^ n ∈ Submodule.span A S) (s d : ℕ) : g ^ s * (g ^ n) ^ d ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A {g} S s d := by
  refine ⟨g ^ s, ?_, (g ^ n) ^ d, ?_, rfl⟩
  · show g ^ s ∈ (Submodule.span O {g} ^ s : Submodule O K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_singleton g)) s
  · have h : (g ^ n) ^ d ∈ (Submodule.span A S ^ d : Submodule A K) := Submodule.pow_mem_pow _ hgn d
    exact (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span h)

theorem isFinitelyGeneratedOnAffines_principalPowMulIntegralClosurePow [Desingularization.PerfectBaseField k] {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)
    (hnc : ∀ x, IsIntegrallyClosed (N.stalkSubalgebra x)) (I : S.IdealSheafData) {g : K} (hg0 : g ≠ 0)
    (hgA : ∀ (U : S.Opens) (hη : genericPoint S ∈ U), g ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη) {n : ℕ} (hgn : ∀ x, g ^ n ∈ N.toIdealSheaf I (N.stalkSubalgebra x))
    (s d : ℕ) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines N (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalPowMulIntegralClosurePow g (N.toIdealSheaf I) s d) := by
  intro U hU hη
  set A := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη
  obtain ⟨S', -, hSA, -, hgen⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_finite_generators_ideal N I ⟨U, hU⟩ hη
  have hN := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isNormal_sectionsSubalgebra N hnc hU hη
  have hcA : ({g} : Set K) ⊆ A := Set.singleton_subset_iff.2 (hgA U hη)
  have hE : ∀ x ∈ U, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalPowMulIntegralClosurePow g (N.toIdealSheaf I) s d (N.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (N.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure A A {g} S' s d) := fun x hx =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powMulIntegralClosurePowEqSpan k A A (N.stalkSubalgebra x) {g} S' s d (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalIdeal g) (N.toIdealSheaf I) le_rfl (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_mem_spec N hU hx) hcA hSA rfl
      (hgen x hx)
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isNoetherianRing_sectionsSubalgebra N ⟨U, hU⟩ hη
  obtain ⟨T, hTS, hTf, hTe⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).fin_span inferInstance (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.powSpanMulIntegralClosure_subset hN hSA hcA s d)
  have hgS : g ^ n ∈ Submodule.span A S' :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_of_forall_mem_spanIn N hU hη fun x hx => by rw [← hgen x hx]; exact hgn x
  refine ⟨T, hTf, hTS.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.powSpanMulIntegralClosure_subset hN hSA hcA s d), ?_, fun x hx => ?_⟩
  · by_contra hne
    have h0 : ∀ f ∈ T, f = 0 := fun f hf => by_contra fun h => hne ⟨f, hf, h⟩
    have hmem : g ^ s * (g ^ n) ^ d ∈ Desingularization.LogRegularModels.spanIn A T := by
      rw [hTe]; exact Submodule.subset_span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.pow_mul_pow_pow_mem_powSpanMulIntegralClosure hgS s d)
    have hbot : Submodule.span A T = ⊥ := (Submodule.span_eq_bot).2 h0
    have : g ^ s * (g ^ n) ^ d = 0 := by
      have h' : g ^ s * (g ^ n) ^ d ∈ Submodule.span A T := hmem
      rw [hbot] at h'; exact h'
    exact mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ (pow_ne_zero _ hg0)) this
  · have hle : A ≤ N.stalkSubalgebra x := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra_le_stalkSubalgebra N hx
    rw [hE x hx, ← Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hle, ← hTe, Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hle]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k K) (ν : Zn ⟶ Z)

theorem toIdealSheaf_map_normalization_eq_spanIn [IsFinite ν] (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) (Jb : Desingularization.LogRegularModels.IdealSheaf k K) (hJb : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines Mn Jb) {U : Z.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint Z ∈ U) (E : Set K) (hESubsetSections : E ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)
    (hEn : ∀ h ∈ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη), ∀ e ∈ E, h * e ∈ E)
    (hJE : ∀ x' : Zn, ν x' ∈ U → Jb (Mn.stalkSubalgebra x') = Desingularization.LogRegularModels.spanIn (Mn.stalkSubalgebra x') E) :
    ∀ x ∈ U, M.toIdealSheaf ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf Mn hJb).map ν) (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) E := by
  intro x hx
  have hW : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage _
  have hη' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.genericPoint_mem_preimage M Mn ν hC hη
  have key : ∀ g : Γ(Z, U), g ∈ ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf Mn hJb).map ν).ideal ⟨U, hU⟩ ↔
      ∀ x' (_ : x' ∈ ν ⁻¹ᵁ U), Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη g ∈ Jb (Mn.stalkSubalgebra x') := by
    intro g
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.mem_comap]
    show (∀ x' (hx' : x' ∈ ν ⁻¹ᵁ U), Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField Mn x'
      ((Zn.presheaf.germ _ x' hx').hom ((ν.app U).hom g)) ∈ Jb (Mn.stalkSubalgebra x')) ↔ _
    refine forall_congr' fun x' => forall_congr' fun hx' => ?_
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ]
    have e : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField Mn (ν ⁻¹ᵁ U) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx') ((ν.app U).hom g) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη g :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsToField_app_eq M Mn ν hC hη _ g
    rw [e]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.idealEqSpanAffineSections k Z M _ ⟨U, hU⟩ hη x hx]
  show ((Submodule.span (M.stalkSubalgebra x) _ : Submodule (M.stalkSubalgebra x) K) : Set K) = (Submodule.span (M.stalkSubalgebra x) E : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη g ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra Mn (ν ⁻¹ᵁ U) hη') E := by
      apply Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_of_forall_mem_spanIn Mn hW
      intro x' hx'
      rw [← hJE x' hx']
      exact (key g).1 hg x' hx'
    have h2 : ∀ w ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra Mn (ν ⁻¹ᵁ U) hη') E,
        ∀ h ∈ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη), h * w ∈ Submodule.span (M.stalkSubalgebra x) E := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem e he => exact fun h hh => Submodule.subset_span (hEn h hh e he)
      | zero => exact fun h _ => by rw [mul_zero]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => exact fun h hh => by rw [mul_add]; exact add_mem (ih₁ h hh) (ih₂ h hh)
      | smul s w _ ih =>
        intro h hh
        show h * ((s : K) * w) ∈ _
        rw [← mul_assoc]
        exact ih _ (mul_mem hh (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_normalization_of_mem_sectionsSubalgebra_preimage M Mn ν hC hU hη hη' s.2))
    simpa using h2 _ h1 1 (one_mem _)
  · rw [Submodule.span_le]
    intro e he
    obtain ⟨g, rfl⟩ := hESubsetSections he
    refine Submodule.subset_span ⟨g, (key g).2 fun x' hx' => ?_, rfl⟩
    rw [hJE x' hx']
    exact Submodule.subset_span he

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sectionsSubalgebra_spansFractionField {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) := by
  intro z
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_ne_zero_mul_eq_of_mem_stalkSubalgebra M hU hη (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.functionFieldMap_mem_stalkSubalgebra_genericPoint M w)
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a, ⟨a, rfl⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b, ⟨b, rfl⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_ne_zero M _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_ne_zero M _ hb)]⟩

theorem exists_fg_localization_normalization [Desingularization.PerfectBaseField k] {A₀ A : Subalgebra k K} (hle : A₀ ≤ A) (hFG : A₀.FG)
    (hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c) (hFr : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A) :
    ∃ B₀ : Subalgebra k K, B₀ ≤ Desingularization.LogRegularModels.normalization A ∧ B₀.FG ∧
      ∀ a ∈ Desingularization.LogRegularModels.normalization A, ∃ c ∈ B₀, ∃ b ∈ B₀, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.normalization A) b ∧ a * b = c := by
  obtain ⟨T, hT, hTe⟩ := Desingularization.SemistableReduction.SemistableCharts.NormalizationFiniteness.exists_finite_spanIn_eq_normalization_of_fg (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) hle hFG hFr hloc
  have hAN : A ≤ Desingularization.LogRegularModels.normalization A := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization A
  have hTSubsetNormalization : T ⊆ Desingularization.LogRegularModels.normalization A := fun t ht => by
    show t ∈ (Desingularization.LogRegularModels.normalization A : Set K); rw [hTe]; exact Submodule.subset_span ht
  refine ⟨Algebra.adjoin k ((A₀ : Set K) ∪ T), Algebra.adjoin_le (Set.union_subset (fun x hx => hAN (hle hx)) hTSubsetNormalization),
    Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.fg_adjoin_union_of_finite hFG hT, fun a ha => ?_⟩
  set B₀ := Algebra.adjoin k ((A₀ : Set K) ∪ T)
  have hA₀B : A₀ ≤ B₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hone : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.normalization A) (1 : K) := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have ha' : a ∈ Desingularization.LogRegularModels.spanIn A T := by rw [← hTe]; exact ha
  clear ha
  unfold Desingularization.LogRegularModels.spanIn at ha'
  induction ha' using Submodule.span_induction with
  | mem t ht => exact ⟨t, Algebra.subset_adjoin (Or.inr ht), 1, B₀.one_mem, hone, mul_one t⟩
  | zero => exact ⟨0, B₀.zero_mem, 1, B₀.one_mem, hone, mul_one 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
    obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
    refine ⟨c1 * b2 + c2 * b1, B₀.add_mem (B₀.mul_mem hc1 hb2) (B₀.mul_mem hc2 hb1), b1 * b2, B₀.mul_mem hb1 hb2,
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
    rw [← h1, ← h2]; ring
  | smul r x _ hx =>
    obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
    obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hloc r r.2
    refine ⟨c2 * c1, B₀.mul_mem (hA₀B hc2) hc1, b2 * b1, B₀.mul_mem (hA₀B hb2) hb1,
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.NormalizationModels.NormalizedBlowupChart.IntegralClosurePow.isUnitIn_mono hAN hu2) hu1, ?_⟩
    show (r : K) * x * (b2 * b1) = c2 * c1
    rw [← h1, ← h2]; ring

variable {O' : Type u} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

theorem exists_pow_baseFunction_mem_image_ideal {Z : Scheme.{u}} [IsIntegral Z] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (pz : Z ⟶ Spec (CommRingCat.of O')) {ϖ' : O'}
    (hϖ : Irreducible ϖ') (e : Z.IdealSheafData) (he : ∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O')
    (U : Z.affineOpens) (hη : genericPoint Z ∈ (U : Z.Opens)) :
    ∃ m : ℕ, M.baseFunction pz ϖ' ^ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη '' (e.ideal U : Set Γ(Z, U)) := by
  have hrad : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseRingToSections pz U ϖ' ∈ (e.ideal U).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro p ⟨hIp, hp⟩
    by_contra hg
    let P : PrimeSpectrum Γ(Z, U) := ⟨p, hp⟩
    have hy := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem U.2 P
    set x := U.2.fromSpec P
    have hinv := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.inv_mem_stalkSubalgebra M U.2 P hy hg
    have hgx : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (M.baseFunction pz ϖ') := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsToField_baseRingToSections M pz U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) ϖ']
      refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_mem_stalkSubalgebra M hy _, fun h0 => ?_, hinv⟩
      exact hg (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective M _ _ (h0.trans (map_zero _).symm)]; exact p.zero_mem)
    have hns : x ∉ e.support := fun hs => (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isUnitIn_baseFunction_iff_ne_closedPoint M pz hϖ x).1 hgx (he x hs)
    have hz : x ∉ Z.zeroLocus (U := (U : Z.Opens)) (e.ideal U) := fun h =>
      hns ((e.mem_support_iff_of_mem (U := U) hy).mpr h)
    rw [Scheme.zeroLocus_def] at hz
    simp only [Set.mem_iInter, not_forall] at hz
    obtain ⟨a, ha, hxa⟩ := hz
    have hu : IsUnit ((Z.presheaf.germ (U : Z.Opens) x hy).hom a) :=
      (Z.mem_basicOpen a x hy).mp (by simpa using hxa)
    have hU' : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) a) := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M x (U : Z.Opens) hy]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isUnitIn_stalkToField_iff M x _).2 hu
    obtain ⟨a', b', hb', hab⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M U.2 P hy hU'.2.2
    have hb'' : b' = a * a' := by
      apply Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective M _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)
      rw [map_mul, ← hab, ← mul_assoc, mul_inv_cancel₀ hU'.2.1, one_mul]
    exact hb' (by rw [hb'']; exact Ideal.mul_mem_right a' p (hIp ha))
  obtain ⟨m, hm⟩ := hrad
  exact ⟨m, _, hm, by rw [map_pow, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsToField_baseRingToSections]⟩

variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K) (Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k K) (ν : Zn ⟶ Z)
  (g : K) (J : Desingularization.LogRegularModels.IdealSheaf k K) (e : Z.IdealSheafData)

structure PrincipalCenterChart where
  U : Z.affineOpens
  hη : genericPoint Z ∈ (U : Z.Opens)
  S : Set K
  s₀ : ℕ
  d₀ : ℕ
  m : ℕ
  gA : g ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη
  Sfin : S.Finite
  Ssub : S ⊆ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)
  Sgen : ∀ R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)), J R = Desingularization.LogRegularModels.spanIn R S
  hsub : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) ⊆ Mn.toModelSpace
  ptn : ∀ x' : Zn, ν x' ∈ (U : Z.Opens) → Mn.stalkSubalgebra x' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη))
  cond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) {g} ^ s : Submodule (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) K) : Set K),
    ∀ h ∈ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη), x * h ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη
  npow : ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) S a =
    Algebra.adjoin k ((Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) S d)
  em : g ^ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη '' (e.ideal U : Set Γ(Z, U))
  pw : ∃ n, g ^ n ∈ Submodule.span (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) S

theorem exists_principalCenterChart_mem_affineOpen [Desingularization.PerfectBaseField k] [IsFinite ν] [IsLocallyNoetherian Zn] (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν)
    (hnc : ∀ x, IsIntegrallyClosed (Mn.stalkSubalgebra x)) (κ : k →+* O') (pz : Z ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (heft : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ) (hkc : ∀ c : k, M.baseFunction pz (κ c) = algebraMap k K c) {ϖ' : O'}
    (hϖ : Irreducible ϖ') (hnor : ∀ x : Z, pz x ≠ IsLocalRing.closedPoint O' → IsIntegrallyClosed (M.stalkSubalgebra x))
    (Jn : Zn.IdealSheafData) (N : ℕ) (hN : ∀ x, M.baseFunction pz ϖ' ^ N ∈ Mn.toIdealSheaf Jn (Mn.stalkSubalgebra x))
    (he : ∀ y ∈ e.support, pz y = IsLocalRing.closedPoint O') (y : Z) :
    ∃ ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν (M.baseFunction pz ϖ') (Mn.toIdealSheaf Jn) e, y ∈ (ch.U : Z.Opens) := by
  obtain ⟨U, hU, hy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_isAffineOpen_mem y
  have hη : genericPoint Z ∈ U := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy
  have hη' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.genericPoint_mem_preimage M Mn ν hC hη
  have hU' : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage ν
  have hAn := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.normalization_sectionsSubalgebra_eq_preimage M Mn ν hC hnc hU hη hη'
  obtain ⟨S, hSf, hSA, -, hSg⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_finite_generators_ideal Mn Jn ⟨ν ⁻¹ᵁ U, hU'⟩ hη'
  obtain ⟨A₀, hle, hFG, hloc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_fg_subalgebra_localization_sectionsSubalgebra M κ pz heft hkc hU hη
  have hFr := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.sectionsSubalgebra_spansFractionField M hU hη
  have hgA := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseFunction_mem_sectionsSubalgebra M pz U hη ϖ'
  obtain ⟨s₀, hs₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.exists_span_pow_mul_normalization_subset (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) A₀ {M.baseFunction pz ϖ'} hle hFG hloc hFr (Set.finite_singleton _)
    (Set.singleton_subset_iff.2 hgA) (by
      rintro R hR ⟨g', hg', hu⟩ z hz
      obtain ⟨x, hx, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
      rw [Set.mem_singleton_iff] at hg'
      subst hg'
      exact Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.spansFractionField_stalkSubalgebra M.toModelOfFunctionField x) (hnor x ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isUnitIn_baseFunction_iff_ne_closedPoint M pz hϖ x).1 hu)) z hz)
  obtain ⟨B₀, hBle, hBFG, hBloc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_fg_localization_normalization hle hFG hloc hFr
  have hFrN : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) := fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hFr z
    exact ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _ ha, b, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _ hb, hb0, rfl⟩
  obtain ⟨d₀, hd₀⟩ := Desingularization.SemistableReduction.NormalizationModels.NormalizedBlowupChart.normalizedBlowupChart_eq_adjoin_integralClosureIdeal B₀ (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) S hBle hBFG hBloc hFrN hSf
  obtain ⟨m, hm⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_pow_baseFunction_mem_image_ideal M pz hϖ e he ⟨U, hU⟩ hη
  refine ⟨⟨⟨U, hU⟩, hη, S, s₀, d₀, m, hgA, hSf, hAn ▸ hSA, fun R hR => ?_, fun R hR => ?_, fun x' hx' => ?_, hs₀, hd₀, hm,
    ⟨N, ?_⟩⟩, hy⟩
  · rw [hAn] at hR
    obtain ⟨x', hx', rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_stalkSubalgebra_eq_of_mem_spec Mn hU' hη' hR
    exact hSg x' hx'
  · rw [hAn] at hR
    obtain ⟨x', -, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_stalkSubalgebra_eq_of_mem_spec Mn hU' hη' hR
    exact ⟨x', rfl⟩
  · rw [hAn]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_mem_spec Mn hU' hx'
  · rw [hAn]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_of_forall_mem_spanIn Mn hU' hη' fun x' hx' => by rw [← hSg x' hx']; exact hN x'

variable {M Mn ν g J e}

theorem exists_uniform_bounds_principalCenterChart [CompactSpace Z] (hch : ∀ y : Z, ∃ ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e, y ∈ (ch.U : Z.Opens)) :
    ∃ s d : ℕ, 0 < d ∧ ∀ y : Z, ∃ ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e, y ∈ (ch.U : Z.Opens) ∧ ch.s₀ + ch.m ≤ s ∧ ch.d₀ ≤ d := by
  choose ch hy using hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Z => (((ch x).U : Z.Opens) : Set Z))
    (fun x => ((ch x).U : Z.Opens).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩)
  refine ⟨t.sup fun x => (ch x).s₀ + (ch x).m, max 1 (t.sup fun x => (ch x).d₀),
    Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun y => ?_⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨ch i, hyi, Finset.le_sup (f := fun x => (ch x).s₀ + (ch x).m) hi,
    le_max_of_le_right (Finset.le_sup (f := fun x => (ch x).d₀) hi)⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {Z Zn : Scheme.{u}} [IsIntegral Z] [IsIntegral Zn] {M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k K} {Mn : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k K} {ν : Zn ⟶ Z}
  {g : K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {e : Z.IdealSheafData}

noncomputable def PrincipalCenterChart.centerPowMulIntegralClosurePow (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) (s d : ℕ) : Set K :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη) (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη)) {g} ch.S s d

theorem isNormal_normalization (A : Subalgebra k K) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.LogRegularModels.normalization A) := fun z hz => Desingularization.SemistableReduction.SchemeModels.Normalization.mem_normalize_of_isIntegral A z hz

theorem centerPowMulIntegralClosurePow_subset_sectionsSubalgebra [Desingularization.PerfectBaseField k] (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) {s d : ℕ} (hs : ch.s₀ ≤ s) :
    ch.centerPowMulIntegralClosurePow s d ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη := by
  rintro f ⟨x, hx, h, hh, rfl⟩
  exact ch.cond s hs x hx h (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.integralClosurePowSpan_subset_of_isNormal (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isNormal_normalization _) ch.Ssub d hh)

theorem normalization_mul_mem_centerPowMulIntegralClosurePow [Desingularization.PerfectBaseField k] (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) (s d : ℕ) :
    ∀ h ∈ Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη), ∀ e ∈ ch.centerPowMulIntegralClosurePow s d, h * e ∈ ch.centerPowMulIntegralClosurePow s d := by
  rintro h hh _ ⟨x, hx, h', hh', rfl⟩
  refine ⟨x, hx, h * h', ?_, by ring⟩
  set A := Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη)
  have h2 : h * h' ∈ Desingularization.LogRegularModels.spanIn A (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A ch.S d) := by
    have := Submodule.smul_mem (Submodule.span A (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A ch.S d)) (⟨h, hh⟩ : A) (Submodule.subset_span hh')
    rwa [Subalgebra.smul_def] at this
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan at h2 ⊢
  rwa [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).span.1] at h2

theorem principalPowMulIntegralClosurePow_eq_spanIn [Desingularization.PerfectBaseField k] (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) (s d : ℕ) (x' : Zn) (hx' : ν x' ∈ (ch.U : Z.Opens)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalPowMulIntegralClosurePow g J s d (Mn.stalkSubalgebra x') = Desingularization.LogRegularModels.spanIn (Mn.stalkSubalgebra x') (ch.centerPowMulIntegralClosurePow s d) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powMulIntegralClosurePowEqSpan k _ _ (Mn.stalkSubalgebra x') {g} ch.S s d (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalIdeal g) J (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _) (ch.ptn x' hx')
    (Set.singleton_subset_iff.2 ch.gA) ch.Ssub rfl (ch.Sgen _ (ch.ptn x' hx'))

theorem toIdealSheaf_map_idealSheaf_eq_spanIn [Desingularization.PerfectBaseField k] [IsFinite ν] (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible M Mn ν) {s d : ℕ} (hJb : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines Mn (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalPowMulIntegralClosurePow g J s d))
    (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) (hs : ch.s₀ ≤ s) {y : Z} (hy : y ∈ (ch.U : Z.Opens)) :
    M.toIdealSheaf ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf Mn hJb).map ν) (M.stalkSubalgebra y) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (ch.centerPowMulIntegralClosurePow s d) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.toIdealSheaf_map_normalization_eq_spanIn M Mn ν hC _ hJb ch.U.2 ch.hη _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.centerPowMulIntegralClosurePow_subset_sectionsSubalgebra ch hs) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.normalization_mul_mem_centerPowMulIntegralClosurePow ch s d) (fun x' hx' => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalPowMulIntegralClosurePow_eq_spanIn ch s d x' hx') y hy

theorem mem_normalizedBlowup_of_mem_spec_adjoin [Desingularization.PerfectBaseField k] (hg0 : g ≠ 0) (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) {s d : ℕ} (hs : ch.s₀ ≤ s) (hd : ch.d₀ ≤ d)
    (hd0 : 0 < d) {y : Z} (hy : y ∈ (ch.U : Z.Opens)) {L : Set K} (hL : L = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (ch.centerPowMulIntegralClosurePow s d)) {j : K}
    {T : Subalgebra k K} (hj : j ∈ L) (hj0 : j ≠ 0)
    (hT : T ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((M.stalkSubalgebra y : Set K) ∪ (fun f => f / j) '' L))) :
    T ∈ Desingularization.LogRegularModels.normalizedBlowup Mn.toModelSpace J := by
  subst hL
  obtain ⟨j', hj', hj'0, hT'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.blowupChartLocalToGlobal k (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη) (M.stalkSubalgebra y) T (ch.centerPowMulIntegralClosurePow s d) j
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_mem_spec M ch.U.2 hy) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.centerPowMulIntegralClosurePow_subset_sectionsSubalgebra ch hs) hj hj0 hT
  have hpr : ∀ a ∈ ch.S, a ≠ 0 → ∀ T' ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη)) ch.S a),
      ∃ g' ∈ ({g} : Set K), g' ≠ 0 ∧ Desingularization.LogRegularModels.spanIn T' {g} = Desingularization.LogRegularModels.spanIn T' {g'} :=
    fun _ _ _ _ _ => ⟨g, rfl, hg0, rfl⟩
  obtain ⟨a, ha, ha0, hTa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.specBlowupChartMemNormalizedChart k _ _ T ch.S {g} j' d s (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.le_normalization _) ch.Sfin ch.Ssub
    hd0 (Set.singleton_subset_iff.2 ch.gA) (ch.npow d hd) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.centerPowMulIntegralClosurePow_subset_sectionsSubalgebra ch hs) hpr hj' hj'0 hT'
  exact (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.mem_normalizedBlowup_of_mem_spec_chart (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) ch.hsub ch.Sgen ha ha0 hTa).1

theorem span_singleton_pow (A : Subalgebra k K) (g : K) (n : ℕ) :
    (Submodule.span A {g} ^ n : Submodule A K) = Submodule.span A {g ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem exists_eq_pow_idealExponent_mul_of_le [Desingularization.PerfectBaseField k] (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) {s d : ℕ} (hs : ch.s₀ + ch.m ≤ s) :
    ∀ f ∈ ch.centerPowMulIntegralClosurePow s d, ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη, f = g ^ ch.m * a := by
  rintro _ ⟨x, hx, h, hh, rfl⟩
  set A := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη
  have hx' : x ∈ (Submodule.span A {g ^ s} : Submodule A K) := by
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.span_singleton_pow]; exact hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have hx2 : (r : K) * g ^ (s - ch.m) ∈ ((Submodule.span A {g} ^ (s - ch.m) : Submodule A K) : Set K) := by
    show _ ∈ (Submodule.span A {g} ^ (s - ch.m) : Submodule A K)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.span_singleton_pow]
    exact Submodule.mem_span_singleton.2 ⟨r, by simp only [Subalgebra.smul_def, smul_eq_mul]⟩
  refine ⟨(r : K) * g ^ (s - ch.m) * h, ch.cond _ (by omega) _ hx2 h (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.integralClosurePowSpan_subset_of_isNormal (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isNormal_normalization _) ch.Ssub d hh), ?_⟩
  rw [Subalgebra.smul_def]
  have e2 : g ^ s = g ^ ch.m * g ^ (s - ch.m) := by rw [← pow_add]; congr 1; omega
  rw [e2]; ring

theorem one_mem_spanIn_centerPowMulIntegralClosurePow [Desingularization.PerfectBaseField k] (ch : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.PrincipalCenterChart M Mn ν g J e) (s d : ℕ) {y : Z} (hu : Desingularization.LogRegularModels.IsUnitIn (M.stalkSubalgebra y) g) :
    (1 : K) ∈ Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (ch.centerPowMulIntegralClosurePow s d) := by
  obtain ⟨n, hn⟩ := ch.pw
  have hf := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.pow_mul_pow_pow_mem_powSpanMulIntegralClosure (O := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M ch.U ch.hη) hn s d
  have hfinv : (g ^ s * (g ^ n) ^ d)⁻¹ ∈ M.stalkSubalgebra y := by
    simp only [mul_inv, ← inv_pow]
    exact mul_mem (pow_mem hu.2.2 _) (pow_mem (pow_mem hu.2.2 _) _)
  have hf0 : g ^ s * (g ^ n) ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hu.2.1) (pow_ne_zero _ (pow_ne_zero _ hu.2.1))
  have h1 := Submodule.smul_mem (Submodule.span (M.stalkSubalgebra y) (ch.centerPowMulIntegralClosurePow s d)) (⟨_, hfinv⟩ : M.stalkSubalgebra y) (Submodule.subset_span hf)
  have e1 : ((⟨_, hfinv⟩ : M.stalkSubalgebra y) • (g ^ s * (g ^ n) ^ d) : K) = 1 := by
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hf0
  rw [e1] at h1
  exact h1

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_toIdealSheaf_subset {S : Scheme.{u}} [IsIntegral S] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K) (I I' : S.IdealSheafData)
    (h : ∀ y, N.toIdealSheaf I (N.stalkSubalgebra y) ⊆ N.toIdealSheaf I' (N.stalkSubalgebra y)) : I ≤ I' := by
  refine Scheme.IdealSheafData.le_def.2 fun U a ha => ?_
  by_cases hη : genericPoint S ∈ (U : S.Opens)
  · have hT : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField N U hη '' (I'.ideal U : Set Γ(S, U)) ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη := by
      rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
    have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField N U hη a ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra N U hη) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField N U hη '' (I'.ideal U : Set Γ(S, U))) :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_of_forall_mem_spanIn N U.2 hη fun x hx => by
        have h2 := h x
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.idealEqSpanAffineSections k S N I U hη x hx, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.idealEqSpanAffineSections k S N I' U hη x hx] at h2
        exact h2 (Submodule.subset_span ⟨a, ha, rfl⟩)
    have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_span_preimage_of_mem_span N hη hT h1
    rwa [Set.preimage_image_eq _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective N U hη), Ideal.span_eq] at h2
  · have hU : (U : S.Opens) = ⊥ := eq_bot_iff.2 fun x hx => (hη (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)).elim
    have : Subsingleton Γ(S, (U : S.Opens)) := by rw [hU]; infer_instance
    rw [Subsingleton.elim a 0]; exact zero_mem _

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter
