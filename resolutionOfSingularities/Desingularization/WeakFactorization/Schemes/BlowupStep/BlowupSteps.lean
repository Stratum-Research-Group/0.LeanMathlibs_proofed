import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.SemistableReduction.SchemeModels.BlowupModelIsoOffCenter
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.DominationAndCompatibility
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRing
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.MulIntegralUnitSeries
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u
namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels

end Desingularization.WeakFactorization.SchemeModels

namespace Desingularization.WeakFactorization.Schemes.BlowupStep
open Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem nonempty_of_mem_span {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R T) (h0 : f ≠ 0) :
    T.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  have h' : f ∈ Submodule.span R (∅ : Set K) := hf
  rw [Submodule.span_empty, Submodule.mem_bot] at h'
  exact h0 h'

theorem ne_zero_of_span_eq {R : Subalgebra k K} {T : Set K} {f f0 : K} (h : _root_.Desingularization.LogRegularModels.spanIn R T = _root_.Desingularization.LogRegularModels.spanIn R {f})
    (hf0 : f0 ∈ T) (h0 : f0 ≠ 0) : f ≠ 0 := by
  rintro rfl
  have h1 : f0 ∈ _root_.Desingularization.LogRegularModels.spanIn R {(0 : K)} := by rw [← h]; exact Submodule.subset_span hf0
  have h2 : f0 ∈ Submodule.span R ({0} : Set K) := h1
  rw [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at h2
  exact h0 h2

theorem isIdeal_congr {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (h : ∀ R ∈ W, J R = J' R) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J' := by
  intro A hA hAW
  obtain ⟨S, h1, h2, h3, h4⟩ := hJ A hA hAW
  exact ⟨S, h1, h2, h3, fun R hR => (h R (hAW hR)).symm.trans (h4 R hR)⟩

theorem isIdeal_of_subset {W W' : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (h : W' ⊆ W) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W' J :=
  fun A hA hAW => hJ A hA (hAW.trans h)

theorem blowup_mono {W W' : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : W ⊆ W') (h : ∀ R ∈ W, J R = J' R) :
    Desingularization.SemistableReduction.SchemeModels.blowup W J ⊆ Desingularization.SemistableReduction.SchemeModels.blowup W' J' := by
  rintro R' ⟨R, hR, j, hj, hj0, hsp, hd⟩
  refine ⟨R, hW hR, j, (h R hR) ▸ hj, hj0, ?_, hd⟩
  rw [← h R hR]
  exact hsp

theorem exists_ne_zero_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hC : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X C) {R : Subalgebra k K}
    (hR : R ∈ X) : ∃ f ∈ C R, f ≠ 0 := by
  obtain ⟨A, hA, hRA, hAX⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.exists_chart_of_mem hX hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hC A hA hAX
  exact ⟨f, by rw [hS R hRA]; exact Submodule.subset_span hfS, hf0⟩

theorem mem_spec_self [Desingularization.PerfectBaseField k] {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    R ∈ _root_.Desingularization.LogRegularModels.spec R :=
  (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).self ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).pt (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isPoint_of_isNormalVariety hX hR)).1

theorem principal_pullback_of_dominates {Y : Scheme.{u}} [IsIntegral Y] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R R' : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec R) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec R') (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) {f : K} (hf0 : f ≠ 0)
    (h : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J R = _root_.Desingularization.LogRegularModels.spanIn R {f}) : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J R' = _root_.Desingularization.LogRegularModels.spanIn R' {f} := by
  have hfm : f ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ R0 ∈ M.spaceOfStalks, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ f ∈ J R0} := by
    show f ∈ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J R
    rw [h]; exact Submodule.subset_span rfl
  obtain ⟨g, R0, ⟨y, rfl⟩, hRy, -⟩ := nonempty_of_mem_span hfm hf0
  have e1 := Desingularization.SemistableReduction.SchemeModels.Domination.pullback_eq_spanIn_of_dominates M (Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k) hR hRy J
  have e2 := Desingularization.SemistableReduction.SchemeModels.Domination.pullback_eq_spanIn_of_dominates M (Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k) hR' (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_trans hRy hd) J
  calc _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J (M.stalkSubalgebra y)) := e2
    _ = _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R (J (M.stalkSubalgebra y))) := (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IntegralUnitSeries.spanIn_spanIn_of_le hd.1 _).symm
    _ = _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R {f}) := by rw [← e1, h]
    _ = _root_.Desingularization.LogRegularModels.spanIn R' {f} := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IntegralUnitSeries.spanIn_spanIn_of_le hd.1 _

theorem compatible_cancel {Y W W' : Scheme.{u}} [IsIntegral Y] [IsIntegral W] [IsIntegral W'] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel Y k K)
    (M1 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W k K) (M2 : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel W' k K) (g : W ⟶ Y) (π : W' ⟶ W) (h1 : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M1 g)
    (h2 : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M2 (π ≫ g)) : Desingularization.SemistableReduction.SchemeModels.IsCompatible M1 M2 π := by
  intro x' b
  obtain ⟨c, hc, d, hd, hd0, hx⟩ := Desingularization.SemistableReduction.SchemeModels.Normalization.spansFractionField_stalkSubalgebra M (g.base (π.base x')) (M1.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (π.base x')).hom b))
  obtain ⟨c0, rfl⟩ := (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mem_stalkSubalgebra M).1 hc
  obtain ⟨d0, rfl⟩ := (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.mem_stalkSubalgebra M).1 hd
  have e1 : ∀ z, Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M1 (π.base x') ((g.stalkMap (π.base x')).hom z) = Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M (g.base (π.base x')) z :=
    fun z => h1 _ z
  have e2 : ∀ z, Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M2 x' ((π.stalkMap x').hom ((g.stalkMap (π.base x')).hom z)) =
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M (g.base (π.base x')) z := by
    intro z
    have h := h2 x' z
    rw [Scheme.Hom.stalkMap_comp] at h
    exact h
  have hb : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M1 (π.base x') b = M1.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (π.base x')).hom b) := rfl
  have key : b * (g.stalkMap (π.base x')).hom d0 = (g.stalkMap (π.base x')).hom c0 := by
    apply Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField_injective M1
    rw [map_mul, e1, e1, hb, hx, div_mul_cancel₀ _ hd0]
  have h3 := congrArg (fun z => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M2 x' ((π.stalkMap x').hom z)) key
  simp only [map_mul, e2] at h3
  show Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M2 x' ((π.stalkMap x').hom b) = M1.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (π.base x')).hom b)
  rw [hx, eq_div_iff hd0, h3]

end Desingularization.WeakFactorization.Schemes.BlowupStep

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels

open Desingularization.WeakFactorization.Schemes.BlowupStep in
theorem step_of_blowup_cartier_subscheme (hB : BlowupEqNormalizedBlowup.{u}) (hC : CartierAtPoint.{u}) (hS : RegularSubscheme.{u}) : SchemeStep.{u} := by
  intro k _ _ K _ _ Y _ M B X C W W' _ _ M1 M2 g g' a a' _hMv hXv hXr _hX'r hRC hOff T1 T2
  have hDU := Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k
  have hPL := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  have hpa : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, R' ∈ _root_.Desingularization.LogRegularModels.spec R' → ∃ f : K, f ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf a) R' = _root_.Desingularization.LogRegularModels.spanIn R' {f} := by
    intro R' hR' hR'sp
    obtain ⟨R, hR, hd⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.exists_dominates_of_mem_normalizedBlowup hR'
    obtain ⟨f, hf0, hf⟩ := T1.principal R hR
    exact ⟨f, hf0, principal_pullback_of_dominates M _ (mem_spec_self hXv hR) hR'sp hd hf0 hf⟩
  have e1 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g') :=
    hC k K Y W' M M2 g' a T2.compatible T2.dominates (fun w' => hpa _ (T2.points w') (hPL K W' M2 w'))
  obtain ⟨π0, hπ0⟩ : ∃ π0 : W' ⟶ W, π0 ≫ g = g' := ⟨T1.blowup.lift g' e1, T1.blowup.lift_comp g' e1⟩
  have hc12 : Desingularization.SemistableReduction.SchemeModels.IsCompatible M1 M2 π0 := compatible_cancel M M1 M2 g π0 T1.compatible (by rw [hπ0]; exact T2.compatible)
  have hsub1 : M1.spaceOfStalks ⊆ X := by rintro _ ⟨x, rfl⟩; exact T1.points x
  have hV1 : _root_.Desingularization.LogRegularModels.IsNormalVariety M1.spaceOfStalks :=
    Desingularization.SemistableReduction.SchemeModels.isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) K W M1 (fun x => Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k K W M1 x (hXr _ (T1.points x)))
  have hIdl1 : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M1.spaceOfStalks C := isIdeal_of_subset hRC.1 hsub1
  obtain ⟨Csh, hCne, hCsh⟩ := Desingularization.SemistableReduction.SchemeModels.idealSheafOfCoherentIdeal k K W M1 C hV1 hIdl1
  have hCsh' : ∀ R ∈ M1.spaceOfStalks, M1.idealOfIdealSheaf Csh R = C R := by rintro _ ⟨x, rfl⟩; exact hCsh x
  have e2 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Csh.comap π0) := by
    refine hC k K W W' M1 M2 π0 Csh hc12 (fun w' => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.dominates_of_isCompatible M1 M2 π0 hc12 w') (fun w' => ?_)
    have hd := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.dominates_of_isCompatible M1 M2 π0 hc12 w'
    have hO := hPL K W' M2 w'
    rw [Desingularization.SemistableReduction.SchemeModels.Domination.pullback_eq_spanIn_of_dominates M1 hDU hO hd (M1.idealOfIdealSheaf Csh), hCsh (π0.base w')]
    obtain ⟨f, hf⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hXv hRC.1).2.2.1 _ (T2.points w')
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at hXv (T1.points (π0.base w')) ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hO).1 hd] at hf
    obtain ⟨f0, hf0C, hf00⟩ := exists_ne_zero_mem hXv hRC.1 (T1.points (π0.base w'))
    exact ⟨f, ne_zero_of_span_eq hf hf0C hf00, hf⟩
  have := M1.ft
  have hN1 : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian M1.s
  obtain ⟨B2, p, hp, hint, U0, hU0, hiso, hprop⟩ : ∃ (B2 : Scheme.{u}) (p : B2 ⟶ W), Desingularization.Blowup.IsBlowupAlongIdealSheaf p Csh ∧
      IsIntegral B2 ∧ ∃ U0 : W.Opens, ∃ _ : Dense (U0 : Set W), IsIso (p ∣_ U0) ∧ IsProper p := by
    have hp := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj Csh
    have hsupp : (Csh.support : Set W) ≠ Set.univ := fun h =>
      Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.genericPoint_not_mem_support hCne (by rw [← SetLike.mem_coe, h]; trivial)
    obtain ⟨hint, U0, hU0, -, hiso⟩ :=
      Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict W (Desingularization.Blowup.blowup Csh) (Desingularization.Blowup.blowup.proj Csh) Csh hp hsupp
    exact ⟨_, _, hp, hint, U0, hU0, hiso, Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hp⟩
  have := hint
  have := hiso
  have := hprop
  have hc3 : Desingularization.SemistableReduction.SchemeModels.IsCompatible M1 (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M1 p U0 hU0) p := Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.compat_modelOfBirational M1 p U0 hU0
  have hc3g : Desingularization.SemistableReduction.SchemeModels.IsCompatible M (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M1 p U0 hU0) (p ≫ g) :=
    Desingularization.SemistableReduction.SchemeModels.compatible_under_composition k K Y W B2 M M1 (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M1 p U0 hU0) g p T1.compatible hc3
  have hpts3 : ∀ b, (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M1 p U0 hU0).stalkSubalgebra b ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C := by
    intro b
    by_cases h1 : (1 : K) ∈ C (M1.stalkSubalgebra (p.base b))
    · rw [Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.stalkSubalgebra_modelOfBirational_eq_of_one_mem M1 p U0 hU0 hDU hPL Csh hp b (by rw [hCsh]; exact h1)]
      exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) hXv hRC.1 (T1.points _) h1
    · rw [← hB k K X C hXv hXr hRC ⟨_, T1.points _, h1⟩]
      exact blowup_mono hsub1 hCsh' (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.space_modelOfBirational_subset_blowup M1 p U0 hU0 hDU hPL Csh hp ⟨b, rfl⟩)
  have e3 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a'.comap (p ≫ g)) :=
    hC k K Y B2 M (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M1 p U0 hU0) (p ≫ g) a' hc3g (fun b => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.dominates_of_isCompatible M _ _ hc3g b)
      (fun b => T2.principal _ (hpts3 b))
  have e4 : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap (p ≫ g)) :=
    hC k K Y B2 M (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M1 p U0 hU0) (p ≫ g) a hc3g (fun b => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.dominates_of_isCompatible M _ _ hc3g b)
      (fun b => hpa _ (hpts3 b) (hPL K B2 _ b))
  obtain ⟨t, ht⟩ : ∃ t : B2 ⟶ W', t ≫ g' = p ≫ g := ⟨T2.blowup.lift _ e3, T2.blowup.lift_comp _ e3⟩
  obtain ⟨s, hs⟩ : ∃ s : W' ⟶ B2, s ≫ p = π0 := ⟨hp.lift π0 e2, hp.lift_comp π0 e2⟩
  have hst : s ≫ t = 𝟙 W' :=
    T2.blowup.hom_ext T2.blowup.1 (by rw [Category.assoc, ht, ← Category.assoc, hs, hπ0]) (Category.id_comp g')
  have htπ : t ≫ π0 = p := T1.blowup.hom_ext e4 (by rw [Category.assoc, hπ0, ht]) rfl
  have hts : t ≫ s = 𝟙 B2 :=
    hp.hom_ext hp.1 (by rw [Category.assoc, hs, htπ]) (Category.id_comp p)
  let e : W' ≅ B2 := ⟨s, t, hst, hts⟩
  have hbl : Desingularization.Blowup.IsBlowupAlongIdealSheaf π0 Csh := by
    have h := hp.iso_hom_comp e
    rw [show e.hom = s from rfl, hs] at h
    exact h
  have hRC1 : IsRegularCenter M1.spaceOfStalks (M1.idealOfIdealSheaf Csh) := by
    refine ⟨Desingularization.WeakFactorization.Schemes.BlowupStep.isIdeal_congr hIdl1 (fun R hR => (hCsh' R hR).symm), fun R hR => ?_⟩
    have e5 := hCsh' R hR
    rw [show idealAt R (M1.idealOfIdealSheaf Csh) = idealAt R C by simp only [idealAt, e5], e5]
    exact hRC.2 R (hsub1 hR)
  have hsupp : (Csh.support : Set W) ⊆ g.base ⁻¹' (B.support : Set Y) := by
    intro w hw
    by_contra hgw
    have h1 : (1 : K) ∈ M.idealOfIdealSheaf B (M.stalkSubalgebra (g.base w)) := Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_idealOfIdealSheaf_of_not_mem_support M hgw
    have h2 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf B) (M1.stalkSubalgebra w) := Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_pullback_of_one_mem M M1 _ (T1.dominates w) h1
    have h3 : (1 : K) ∈ C (M1.stalkSubalgebra w) := hOff _ (T1.points w) h2
    rw [← hCsh w] at h3
    exact Desingularization.SemistableReduction.SchemeModels.notMemSupportOfOneMemIdeal k K W M1 Csh w h3 hw
  exact ⟨π0, hπ0, Csh, hS k K W M1 Csh hRC1, hsupp, hbl⟩

end Desingularization.WeakFactorization.SchemeModels
