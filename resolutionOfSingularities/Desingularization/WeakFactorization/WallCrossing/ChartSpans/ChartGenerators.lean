import Desingularization.WeakFactorization.WallCrossing.MonoidSpans.ConeMonoids
import Desingularization.WeakFactorization.WallDivisorRadicalEq.MonomialSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing.ChartSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.WallDivisorRadicalEq

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable (F : GradedExtension k K L) (Ch : ToricChart k K) (R : Subalgebra k K) (κ : Fin Ch.dim → ℤ)

def chartGenerators : Set L := {x | ∃ r ∈ R, ∃ m ∈ Ch.exponentCone, ∃ c : ℤ, x = F.embedding r * liftedMonomial F Ch (m + c • κ)}

def chartSpan : Submodule k L := Submodule.span k (chartGenerators F Ch R κ)

end

section
variable {F : GradedExtension k K L} {Ch : ToricChart k K} {R : Subalgebra k K} {κ : Fin Ch.dim → ℤ}

theorem mul_mem_chartGenerators {x y : L} (hx : x ∈ chartGenerators F Ch R κ) (hy : y ∈ chartGenerators F Ch R κ) : x * y ∈ chartGenerators F Ch R κ := by
  obtain ⟨r, hr, m, hm, c, rfl⟩ := hx
  obtain ⟨r', hr', m', hm', c', rfl⟩ := hy
  refine ⟨r * r', R.mul_mem hr hr', m + m', add_mem_cone hm hm', c + c', ?_⟩
  rw [map_mul, show m + m' + (c + c') • κ = (m + c • κ) + (m' + c' • κ) by rw [add_smul]; abel, liftedMonomial_add F Ch (m + c • κ) (m' + c' • κ)]
  ring

theorem mul_mem_chartSpan {x y : L} (hx : x ∈ chartSpan F Ch R κ) (hy : y ∈ chartSpan F Ch R κ) : x * y ∈ chartSpan F Ch R κ := by
  have h := Submodule.mul_mem_mul hx hy
  rw [chartSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_chartGenerators ha hb

theorem monomial_mem_chartSpan {m : Fin Ch.dim → ℤ} (hm : m ∈ Ch.exponentCone) (c : ℤ) : liftedMonomial F Ch (m + c • κ) ∈ chartSpan F Ch R κ := by
  exact Submodule.subset_span ⟨1, R.one_mem, m, hm, c, by rw [map_one, one_mul]⟩

theorem embedding_mem_chartSpan {r : K} (hr : r ∈ R) : F.embedding r ∈ chartSpan F Ch R κ := by
  exact Submodule.subset_span ⟨r, hr, 0, zero_mem_cone Ch, 0, by rw [zero_smul, add_zero, liftedMonomial_zero, mul_one]⟩

theorem one_mem_chartSpan : (1 : L) ∈ chartSpan F Ch R κ := by
  simpa using embedding_mem_chartSpan (F := F) (Ch := Ch) (κ := κ) R.one_mem

theorem monomial_span_le_chartSpan {R0 : Subalgebra k K} (h : R0 ≤ R) : monomialSpan F Ch R0 ≤ chartSpan F Ch R κ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, hr, m, hm, rfl⟩
  exact Submodule.subset_span ⟨r, h hr, m, hm, 0, by rw [zero_smul, add_zero]⟩

theorem exists_sub_mem_degree_zero (hdeg0 : ∀ m ∈ Ch.exponentCone, ∀ c : ℤ, Ch.weight (m + c • κ) = 0 → Ch.monomial (m + c • κ) ∈ R) {t : L}
    (ht : t ∈ chartSpan F Ch R κ) : ∃ γ ∈ R, t - F.embedding γ ∈ Desingularization.WeakFactorization.InvariantCharts.nonzeroDegrees F := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, m, hm, c, rfl⟩ := hx
    by_cases hw : Ch.weight (m + c • κ) = 0
    · refine ⟨r * Ch.monomial (m + c • κ), R.mul_mem hr (hdeg0 m hm c hw), ?_⟩
      rw [liftedMonomial, hw, zpow_zero, mul_one, map_mul, sub_self]
      exact zero_mem _
    · refine ⟨0, R.zero_mem, ?_⟩
      rw [map_zero, sub_zero]
      have hx : F.embedding r * liftedMonomial F Ch (m + c • κ) ∈ F.grading.pc (fun _ => Ch.weight (m + c • κ)) :=
        (F.mem_grading_iff _ _).2 ⟨r * Ch.monomial (m + c • κ), by rw [liftedMonomial, map_mul, mul_assoc]⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (fun h => hw (congrFun h 0)) hx)
  | zero => exact ⟨0, R.zero_mem, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, R.add_mem ha hb, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hxa hyb
  | smul a x _ hx =>
    obtain ⟨g, hg, h⟩ := hx
    refine ⟨a • g, R.smul_mem hg a, ?_⟩
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ a h

end

theorem exists_point_over (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (Wd : Wall F Y I) {R0 R : Subalgebra k K}
    (Ch : ToricChart k K) (hCh : Ch.IsChartAt F Wd R0) (hR0 : R0 ∈ Wd.space) (hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hdom : _root_.Desingularization.LogRegularModels.Dominates R R0) (κ : Fin Ch.dim → ℤ)
    (hdeg0 : ∀ m ∈ Ch.exponentCone, ∀ c : ℤ, Ch.weight (m + c • κ) = 0 → Ch.monomial (m + c • κ) ∈ R)
    (hE : ∃ m ∈ Ch.exponentCone, ∃ c : ℤ, Ch.weight (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ)) = 0 ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ)))) :
    ∃ R' ∈ Wd.base, R0 ≤ F.degreeZero R' ∧ _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero R') R0 ∧ (1 : L) ∈ Wd.boundary R' := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨_, _, hbase, hspace, _, _⟩ := Wd.cover
  rw [hspace, Set.mem_iUnion₂] at hR0
  obtain ⟨A, hA, hR0A⟩ := hR0
  
  let B : Subalgebra k L := (chartSpan F Ch R κ).toSubalgebra one_mem_chartSpan (fun _ _ hx hy => mul_mem_chartSpan hx hy)
  have hgen : ∀ x ∈ chartGenerators F Ch R κ, ∃ l : ℤ, x ∈ F.grading.pc (fun _ => l) := by
    rintro _ ⟨r, hr, m, hm, c, rfl⟩
    exact ⟨Ch.weight (m + c • κ), (F.mem_grading_iff _ _).2 ⟨r * Ch.monomial (m + c • κ), by rw [liftedMonomial, map_mul, mul_assoc]⟩⟩
  have hBinv : F.grading.IsInvariant B := by
    intro x hx
    have hx' : x ∈ chartSpan F Ch R κ := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl⟩ := hgen y hy
      exact Submodule.mem_iSup_of_mem (fun _ => l) (Submodule.mem_inf.2 ⟨hl, (Submodule.subset_span hy : y ∈ chartSpan F Ch R κ)⟩)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ a hy
  have hdzB : F.degreeZero B ≤ R := by
    intro x hx
    have hx' : F.embedding x ∈ chartSpan F Ch R κ := hx
    obtain ⟨γ, hγ, hsub⟩ := exists_sub_mem_degree_zero hdeg0 hx'
    have h0 : F.embedding x - F.embedding γ ∈ F.homogeneousPart 0 := by
      rw [← map_sub]
      exact (F.mem_grading_iff 0 _).2 ⟨x - γ, by rw [zpow_zero, mul_one]⟩
    have h := Desingularization.WeakFactorization.InvariantCharts.eq_zero_of_mem_nonzeroDegrees F h0 hsub
    rw [sub_eq_zero] at h
    have hxγ : x = γ := F.embedding.toRingHom.injective h
    rw [hxγ]
    exact hγ
  
  obtain ⟨R'', ⟨hR''spec, hR''dom⟩, -⟩ := hB.centre hRloc hdzB
  obtain ⟨R₁, hR₁spec, -, hR₁dom⟩ := LocalizationFacts.exists_lying_over F hBinv hR''spec
  have hR₁loc := (hB.spec_iff.1 hR₁spec).1
  obtain ⟨O, hOval, hOdom⟩ := hB.val_ex hR₁loc
  have hOloc := (hB.val hOval).1
  have hBO : B ≤ O := (Desingularization.WeakFactorization.WallDivisorRadicalEq.le_of_mem_spec hR₁spec).trans hOdom.1
  have hA'O : ∀ A' ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A') → A' ≤ O := by
    intro A' hA' hR0A' a ha
    exact hBO (show a ∈ B from monomial_span_le_chartSpan (κ := κ) hdom.1 (mem_monomialSpan_of_mem_chart hCh.2.1 hA' hR0A' ha))
  have hcentre : ∀ A' ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A') →
      ∃ R2, R2 ∈ _root_.Desingularization.LogRegularModels.spec A' ∧ _root_.Desingularization.LogRegularModels.Dominates O R2 :=
    fun A' hA' hR0A' => (hB.centre hOloc (hA'O A' hA' hR0A')).exists
  obtain ⟨R', hR'spec, hR'dom⟩ := hcentre A hA hR0A
  have hR'base : R' ∈ Wd.base := by
    rw [hbase]
    exact Set.mem_iUnion₂.2 ⟨A, hA, hR'spec⟩
  have huniq : ∀ A' ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A') →
      R' ∈ _root_.Desingularization.LogRegularModels.spec A' := by
    intro A' hA' hR0A'
    obtain ⟨R2, hR2spec, hR2dom⟩ := hcentre A' hA' hR0A'
    have hR2base : R2 ∈ Wd.base := by
      rw [hbase]
      exact Set.mem_iUnion₂.2 ⟨A', hA', hR2spec⟩
    have h := Wd.isVariety_base.2 R2 hR2base R' hR'base O hOval hR2dom hR'dom
    rw [← h]
    exact hR2spec
  have hunit : ∀ {x : L}, x ∈ R' → x ≠ 0 → x⁻¹ ∈ O → _root_.Desingularization.LogRegularModels.IsUnitIn R' x :=
    fun hx h0 hinv => LocalizationFacts.isUnit_of_dominates hR'dom hx ⟨hR'dom.1 hx, h0, hinv⟩
  have hAR' : A ≤ R' := Desingularization.WeakFactorization.WallDivisorRadicalEq.le_of_mem_spec hR'spec
  
  have hR0le : R0 ≤ F.degreeZero R' := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hR0A).2.2 x hx
    have hb' : F.embedding b ∈ R' := hAR' (show F.embedding b ∈ A from hb)
    have hbinvO : (F.embedding b)⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact hBO (show F.embedding b⁻¹ ∈ B from embedding_mem_chartSpan (F := F) (Ch := Ch) (κ := κ) (hdom.1 hbu.2.2))
    have hbU := hunit hb' ((map_ne_zero F.embedding).2 hbu.2.1) hbinvO
    show F.embedding (a / b) ∈ R'
    rw [map_div₀, div_eq_mul_inv]
    exact R'.mul_mem (hAR' (show F.embedding a ∈ A from ha)) hbU.2.2
  have hnu : _root_.Desingularization.LogRegularModels.nonUnits R0 ⊆ _root_.Desingularization.LogRegularModels.nonUnits (F.degreeZero R') := by
    rintro x ⟨hxR0, hxnu⟩
    refine ⟨hR0le hxR0, fun hxu => ?_⟩
    have hxR := hdom.2 ⟨hxR0, hxnu⟩
    have hxR'' : x ∈ R'' := Desingularization.WeakFactorization.WallDivisorRadicalEq.le_of_mem_spec hR''spec
      (show F.embedding x ∈ B from embedding_mem_chartSpan (F := F) (Ch := Ch) (κ := κ) (hdom.1 hxR0))
    have hxnuR'' : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R'' :=
      ⟨hxR'', fun hu => hxR.2 ⟨hR''dom.1 hxR'', hu.2.1, hR''dom.1 hu.2.2⟩⟩
    have hxnuR₁ := hR₁dom.2 hxnuR''
    have hexR₁ : F.embedding x ∈ _root_.Desingularization.LogRegularModels.nonUnits R₁ := by
      refine ⟨hxnuR₁.1, fun hu => hxnuR₁.2 ⟨hxnuR₁.1, fun h => hu.2.1 (by rw [h, map_zero]), ?_⟩⟩
      show F.embedding x⁻¹ ∈ R₁
      rw [map_inv₀]
      exact hu.2.2
    have hexO := hOdom.2 hexR₁
    refine hexO.2 ⟨hR'dom.1 (hR0le hxR0), (map_ne_zero F.embedding).2 hxu.2.1, ?_⟩
    rw [← map_inv₀]
    exact hR'dom.1 hxu.2.2
  
  have hlmR' : liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) ∈ R' := by
    have hmono : Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) ∈
        weightIdeal F Wd.charts (Ch.weight (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch)) R0 := by
      rw [hCh.2.1]
      exact Submodule.subset_span ⟨_, ⟨boundaryExponent_mem_cone Ch, rfl⟩, rfl⟩
    have hmono' : Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) ∈
        Submodule.span R0 {g : K | ∃ A' ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A') ∧
          F.embedding g * F.gradingElement ^ Ch.weight (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) ∈
            Algebra.adjoin k (F.embedding '' (R0 : Set K) ∪ (A' : Set L))} := hmono
    show F.embedding (Ch.monomial _) * F.gradingElement ^ Ch.weight _ ∈ R'
    generalize Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) = y at hmono' ⊢
    induction hmono' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨A', hA', hR0A', hz⟩ := hz
      refine Algebra.adjoin_le ?_ hz
      rintro _ (⟨w, hw, rfl⟩ | hw)
      · exact hR0le hw
      · exact Desingularization.WeakFactorization.WallDivisorRadicalEq.le_of_mem_spec (huniq A' hA' hR0A') hw
    | zero => rw [map_zero, zero_mul]; exact R'.zero_mem
    | add z w _ _ hz hw => rw [map_add, add_mul]; exact R'.add_mem hz hw
    | smul r z _ hz =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
      exact R'.mul_mem (hR0le r.2) hz
  
  obtain ⟨m, hm, c, hw0, hu⟩ := hE
  have hprod : liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) * liftedMonomial F Ch (m + c • κ) =
      F.embedding (Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ))) := by
    rw [← liftedMonomial_add, liftedMonomial, hw0, zpow_zero, mul_one]
  have hune : F.embedding (Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ))) ≠ 0 :=
    (map_ne_zero F.embedding).2 hu.2.1
  have hne : liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) ≠ 0 :=
    left_ne_zero_of_mul (hprod ▸ hune)
  have hinv : (liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch))⁻¹ =
      liftedMonomial F Ch (m + c • κ) * (F.embedding (Ch.monomial (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch + (m + c • κ))))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hune, ← hprod, inv_mul_cancel_left₀ hne]
  have hinvO : (liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch))⁻¹ ∈ O := by
    rw [hinv, ← map_inv₀]
    exact hBO (B.mul_mem (show _ ∈ B from monomial_mem_chartSpan (F := F) (R := R) (κ := κ) hm c)
      (show _ ∈ B from embedding_mem_chartSpan (F := F) (Ch := Ch) (κ := κ) hu.2.2))
  have hlmU := hunit hlmR' hne hinvO
  
  have hrad := hCh.2.2.1 A hA hR0A R' hR'spec hR0le
  rw [prod_boundary_eq_liftedMonomial] at hrad
  have h1 : (1 : L) ∈ _root_.Desingularization.LogRegularModels.radical R'
      {liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch)} := by
    refine ⟨R'.one_mem, 1, ?_⟩
    have hsm : (⟨_, hlmU.2.2⟩ : R') • liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) ∈
        Submodule.span R' {liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch)} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [Subalgebra.smul_def, smul_eq_mul] at hsm
    rw [pow_one]
    have h1eq : (1 : L) = (liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch))⁻¹ *
        liftedMonomial F Ch (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch) := (inv_mul_cancel₀ hne).symm
    rw [h1eq]
    exact hsm
  rw [← hrad] at h1
  obtain ⟨-, N, hN⟩ := h1
  rw [one_pow, (LocalizationFacts.ideal_stalk_subset_and_span hB Wd.isVariety_base Wd.isIdeal_boundary hR'base).2] at hN
  exact ⟨R', hR'base, hR0le, ⟨hR0le, hnu⟩, hN⟩

end Desingularization.WeakFactorization.WallCrossing.ChartSpans
