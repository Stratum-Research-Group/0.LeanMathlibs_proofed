import Desingularization.WeakFactorization.ChamberResolution.WallExponents
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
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
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {C : Chamber F}

theorem adjacent_wall_facts {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} (hadj : Wd.minus = C ∨ Wd.plus = C) :
    (∀ R ∈ C.base, R ∈ Wd.base) ∧ C.boundary = Wd.boundary := by
  rcases hadj with h | h <;> subst h
  · refine ⟨fun R hR => ?_, Wd.minus_boundary_eq⟩
    rw [Wd.minus_base_eq] at hR
    exact (show R ∈ Wd.base ∧ _ from hR).1
  · refine ⟨fun R hR => ?_, Wd.plus_boundary_eq⟩
    rw [Wd.plus_base_eq] at hR
    exact (show R ∈ Wd.base ∧ _ from hR).1

private theorem monomial_add_of_chart (Ch : ToricChart k K) (a b : Fin Ch.dim → ℤ) :
    Ch.monomial (a + b) = Ch.monomial a * Ch.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem exists_toricPoint_wall_condition (hT : ExistsToricPointOnBlowup.{u}) (hTN : ToricPointLiftsToBlowup.{u}) (hTF : ToricPointMonoidSplits.{u}) (hMT : MonomialsAreToric.{u})
    (hMM : ToricPointMonomialMemIff.{u}) (hDw : WallDivisorIdealIsIdeal.{u}) (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k]
    {V : _root_.Desingularization.LogRegularModels.Model k K} {m : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hres : IsResolution F C V m) :
    ∀ (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I), (Wd.minus = C ∨ Wd.plus = C) →
    ∀ R ∈ V, ∀ R0 ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R R0 → ∀ Ch : ToricChart k K, Ch.IsChartAt F Wd R0 →
      ∃ T : ToricPoint Ch R (chamberDivisorIdeal F C), (∃ (a b : ℕ)
        (e : AddSubgroup.closure (T.faceMonoid : Set (Fin Ch.dim → ℤ)) ≃+ (Fin a → ℤ) × (Fin b → ℤ)),
        ∀ q : AddSubgroup.closure (T.faceMonoid : Set (Fin Ch.dim → ℤ)), (q : Fin Ch.dim → ℤ) ∈ T.faceMonoid ↔ ∀ i, 0 ≤ (e q).1 i) ∧
      ∀ s : ℤ, (s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) →
      ∃ κ : Fin Ch.dim → ℤ, Ch.weight κ = Wd.weightBound ∧ (∀ j ∈ T.freeCoords, κ j = 0) ∧
        (∀ e ∈ Ch.exponentCone, Wd.weightBound • e - Ch.weight e • κ ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin Ch.dim))))) ∧
        (∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ 0 < s * Ch.coordWeight j0 ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) ∧
          _root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial (Wd.weightBound • Pi.single j0 1 - Ch.coordWeight j0 • κ))) ∧
        _root_.Desingularization.LogRegularModels.pullback Wd.space (weightIdeal F Wd.charts (s * Wd.weightBound)) R = _root_.Desingularization.LogRegularModels.spanIn R {Ch.monomial (s • κ)} ∧
        ((∀ A ∈ Wd.charts, ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R' → (1 : L) ∈ Wd.boundary R') → (1 : K) ∈ chamberDivisorIdeal F C R) := by
  have hSP := ChartProperties.subalgebraSpectrumProperties k
  intro Y I Wd hadj R hR R0 hR0 hd Ch hCh
  obtain ⟨R1, hR1, hdR1, hd10, Inv, hP, hsf, hbd, T, hFs⟩ :=
    exists_toricPoint_of_isResolution hT hTN hMT hDw hCE hCC hres hadj hR hR0 hd hCh
  have hsm : Ch.IsSmoothAt Ch.center := by rw [hCh.1]; exact hCh.2.2.2.2
  have hle : R1 ≤ R := hdR1.1
  have hsub : _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R ⊆ (R : Set K) := by
    apply IdealSheaves.spanIn_subset_of_subset
    rintro f ⟨R'', hR'', hdR'', hf⟩
    have hcoh := isIdeal_chamberIdeal hDw hCE hCC hadj
    have h4 : C.space = ⋃ A ∈ C.charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) := C.cover.2.2.2.1
    have hR''' := hR''
    rw [h4] at hR'''
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR'''
    have hsp : _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ⊆ C.space := by
      rw [h4]
      exact fun x hx => Set.mem_biUnion hA hx
    obtain ⟨S, -, hSA, -, hJ⟩ := hcoh (F.degreeZero A) (C.cover.2.1 A hA).2.2 hsp
    rw [hJ R'' hRA] at hf
    exact hdR''.1 (IdealSheaves.spanIn_subset_of_subset (fun x hx => IdealSheaves.le_of_mem_spec hSP hRA (hSA hx)) hf)
  have hsnc : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (chamberDivisorIdeal F C) R :=
    snc_congr_radical (hres.snc R hR) (by simp only [chamberDivisorIdeal]; rw [radical_radical hsub])
  refine ⟨T, hTF Ch R _ T hsm hsnc, ?_⟩
  intro s hs
  obtain ⟨⟨κ, hκe, hκi, hκw⟩, hj0⟩ := hsf s hs
  have hs1 : s = 1 ∨ s = -1 := hs.imp (·.1) (·.1)
  obtain ⟨h1, h2, h3, h4⟩ := wall_exponent_properties hMM hP hle T hFs hsm hs1 Wd.weightBound_pos
    (cone_subset_invertedCone Ch Inv hκe) hκi hκw hj0
  refine ⟨s • κ, h1, h2, h3, h4, ?_, ?_⟩
  · have hss : s • s • κ = κ := by rcases hs1 with rfl | rfl <;> simp
    rw [hss]
    apply Set.Subset.antisymm
    · apply IdealSheaves.spanIn_subset_spanIn_of_subset
      rintro f ⟨R', hR', hdR', hf⟩
      have hloc : IsLocalSubalgebra R :=
        ToricResolution.PrincipalMonomialIdeals.isLocalSubalgebra_of_mem_normalizedBlowup hSP (hres.eq_blowup ▸ hR)
      have hR'0 : R' = R0 := NormalVarietyProperties.eq_of_dominates_of_mem_variety hSP Wd.isVariety_space hR' hR0 hloc hdR' hd
      subst hR'0
      rw [hCh.2.1 (s * Wd.weightBound)] at hf
      refine ((IdealSheaves.spanIn_subset_spanIn_of_le hd.1 _).trans (IdealSheaves.spanIn_subset_spanIn_of_subset ?_)) hf
      rintro _ ⟨e, ⟨he1, he2⟩, rfl⟩
      have hmem : Ch.monomial (e - κ) ∈ R := by
        apply hle
        apply IdealSheaves.le_of_mem_spec hSP hP.mem_spec
        apply Algebra.subset_adjoin
        refine Or.inr ⟨e - κ, ⟨?_, ?_⟩, rfl⟩
        · intro j hj hjI
          have ha := cone_subset_invertedCone Ch Inv he1 j hj hjI
          have hb := hκi j hj hjI
          simp only [Pi.sub_apply, Pi.neg_apply] at ha hb ⊢
          linarith
        · show Ch.weightHom (e - κ) = 0
          rw [map_sub]
          change Ch.weight e - Ch.weight κ = 0
          rw [he2, hκw, sub_self]
      have hek : Ch.monomial e = Ch.monomial (e - κ) * Ch.monomial κ := by
        rw [← monomial_add_of_chart, sub_add_cancel]
      rw [hek]
      exact (Submodule.span _ _).smul_mem (⟨_, hmem⟩ : R) (Submodule.subset_span (Set.mem_singleton _))
    · apply IdealSheaves.spanIn_subset_spanIn_of_subset
      rintro _ rfl
      apply Submodule.subset_span
      refine ⟨R0, hR0, hd, ?_⟩
      rw [hCh.2.1 (s * Wd.weightBound)]
      exact Submodule.subset_span ⟨κ, ⟨hκe, hκw⟩, rfl⟩
  · intro hB
    have hC1 : (1 : K) ∈ chamberBoundaryIdeal F C R1 := by
      simp only [chamberBoundaryIdeal, Set.mem_ofPred_eq]
      refine ⟨R1.one_mem, ?_⟩
      intro A hA _ R' hR'A hle'
      have hR'base : R' ∈ C.base := by
        rw [C.cover.2.2.1]
        exact Set.mem_biUnion hA hR'A
      have h5 := (adjacent_wall_facts hadj).1 R' hR'base
      rw [Wd.cover.2.2.1] at h5
      obtain ⟨A', hA', hR'A'⟩ := Set.mem_iUnion₂.mp h5
      have h6 := hB A' hA' R' hR'A' (hd10.1.trans hle')
      rw [(adjacent_wall_facts hadj).2]
      simp only [_root_.Desingularization.LogRegularModels.radical, Set.mem_ofPred_eq, map_one]
      exact ⟨R'.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h6⟩
    have hprod := hbd hC1 _ (sum_puncturedInterval (chamberPeriod F C))
    have hci : (1 : K) ∈ chamberIdeal F C R1 := Submodule.subset_span ⟨1, hC1, 1, hprod, (mul_one 1).symm⟩
    simp only [chamberDivisorIdeal, _root_.Desingularization.LogRegularModels.radical, Set.mem_ofPred_eq]
    refine ⟨R.one_mem, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span (Submodule.subset_span ⟨R1, hR1, hdR1, hci⟩)

end

end Desingularization.WeakFactorization.ChamberResolution
