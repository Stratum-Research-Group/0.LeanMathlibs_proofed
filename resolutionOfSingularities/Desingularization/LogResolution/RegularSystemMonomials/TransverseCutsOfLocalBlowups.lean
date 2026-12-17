import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedExtension
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupPointMonomials
import Desingularization.SemistableReduction.Patching.LogBlowupPointTransitivity
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_unit_mul {R : Subalgebra k K} {u m : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) :
    _root_.Desingularization.LogRegularModels.spanIn R {u * m} = _root_.Desingularization.LogRegularModels.spanIn R {m} := by
  obtain ⟨huR, hu0, huinv⟩ := hu
  have hU : IsUnit (⟨u, huR⟩ : R) :=
    ⟨⟨⟨u, huR⟩, ⟨u⁻¹, huinv⟩, Subtype.ext (by simp [hu0]), Subtype.ext (by simp [hu0])⟩, rfl⟩
  have hsmul : u * m = (⟨u, huR⟩ : R) • m := rfl
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [hsmul, Submodule.span_singleton_smul_eq hU]

theorem spanIn_subset (R : Subalgebra k K) {X : Set K} (hX : X ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  let P : Submodule R K :=
    { carrier := (R : Set K)
      add_mem' := fun ha hb => R.add_mem ha hb
      zero_mem' := R.zero_mem
      smul_mem' := fun c _ hy => R.mul_mem c.2 hy }
  exact (Submodule.span_le (p := P)).2 hX hx
end

private theorem le_of_mem_spec_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem isUnitIn_mono_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A B : Subalgebra k K} (h : A ≤ B) {x : K}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn A x) :
    _root_.Desingularization.LogRegularModels.IsUnitIn B x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

private theorem spanIn_spanIn_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) (X : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R X) =
      _root_.Desingularization.LogRegularModels.spanIn R X := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_span]

theorem transverseCutOfLocalBlowup_of_logChart (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hTC : Desingularization.LogResolution.RegularSystemMonomials.ExistsLogChartOfTransverseCut k) (hCF : Desingularization.LogResolution.RegularSystemMonomials.FreeOfLogChartNonUnits k) (hPE : Desingularization.LogResolution.RegularSystemMonomials.CenterIdealEqSpanOfExtends k) : Desingularization.LogResolution.RegularSystemMonomials.TransverseCutOfLocalBlowup k := by
  intro K _ _ π ξ R S c g hR hS hξ hg hg0 hπR hπS hT hLB hN hSξ
  have hSP := subalgebraSpectrumProperties k
  have hExt := LogCharts.logChartSaturatedExtension_of_subalgebraSpectrumProperties k hSP
  obtain ⟨A, r, c₁, d, e, Q, y, W, a₀, b, hch, hRA, -, hunit, hmon, -, hnuξ⟩ :=
    hTC K π ξ R c g hR hξ hg hg0 hπR hT
  obtain ⟨hdom, E, hEfin, hEmon, hSnorm⟩ := hLB
  obtain ⟨hmA, -⟩ := hch.2.2.2.2.1
  have hQA : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ A := fun a ha =>
    hmA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hAR : A ≤ R := le_of_mem_spec_aux hRA
  have hRS : R ≤ S := hdom.1
  obtain ⟨D, hDfin, hDeq⟩ := LogBlowupPoint.exists_finite_adjoin_laurentMonomial_eq (R := R) e
    (_root_.Desingularization.LogRegularModels.monomials π R)
    (fun m hm => by obtain ⟨a, -, h⟩ := hmon m hm; exact ⟨a, h⟩) hEfin hEmon
  set M : AddSubmonoid (Fin r → ℤ) := Q ⊔ AddSubmonoid.closure D with hM
  set Q' := _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M
    with hQ'
  have hMD : M ≤ LogCharts.LogBlowupPoints.monomialSubmonoid e (Algebra.adjoin k (↑R ∪ E)) := by
    refine sup_le ?_ ?_
    · intro a ha
      rw [LogCharts.LogBlowupPoints.mem_monomialSubmonoid]
      exact Algebra.subset_adjoin (Or.inl (hAR (hQA a ha)))
    · rw [AddSubmonoid.closure_le]
      intro a ha
      rw [SetLike.mem_coe, LogCharts.LogBlowupPoints.mem_monomialSubmonoid, hDeq]
      exact Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
  have hMFG : M.FG := by
    obtain ⟨s, hs, hsfin⟩ := (AddSubmonoid.fg_iff Q).1 hch.2.1
    refine (AddSubmonoid.fg_iff M).2 ⟨s ∪ _, ?_, hsfin.union hDfin⟩
    rw [AddSubmonoid.closure_union, hs]
  have hQ'FG : Q'.FG :=
    _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation M hMFG
  have hMQ' : M ≤ Q' :=
    _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation M
  have hQQ' : Q ≤ Q' := le_sup_left.trans hMQ'
  have hsat : ∀ (a : Fin r → ℤ) (n : ℕ), 0 < n → n • a ∈ Q' → a ∈ Q' := fun a n hn h =>
    _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem
      M a n hn h
  set A' : Subalgebra k K :=
    Algebra.adjoin k (↑A ∪ {f : K | ∃ a ∈ Q', f = LogCharts.laurentMonomial e a}) with hA'
  have hAA' : A ≤ A' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hu : g / LogCharts.laurentMonomial e a₀ * LogCharts.laurentMonomial e a₀ = g :=
    div_mul_cancel₀ g (LogBlowupPoint.laurentMonomial_ne_zero e a₀)
  have hrad : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A',
      _root_.Desingularization.LogRegularModels.radical R' (principalIdeal g R') =
        _root_.Desingularization.LogRegularModels.radical R' {LogCharts.laurentMonomial e a₀} := by
    intro R' hR'
    have hspan : _root_.Desingularization.LogRegularModels.spanIn R' {g} =
        _root_.Desingularization.LogRegularModels.spanIn R' {LogCharts.laurentMonomial e a₀} := by
      conv_lhs => rw [← hu]
      exact spanIn_unit_mul (isUnitIn_mono_aux (hAA'.trans (le_of_mem_spec_aux hR')) hunit)
    unfold _root_.Desingularization.LogRegularModels.radical principalIdeal
    rw [hspan, spanIn_spanIn_aux]
  obtain ⟨-, hch'⟩ := hExt K (principalIdeal g) (principalIdeal g) A r c₁ d e Q Q' y W a₀ hch hQQ' hQ'FG hsat hrad
  have hA'le : A' ≤ _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k (↑R ∪ E)) := by
    rw [hA', Algebra.adjoin_le_iff]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact LogCharts.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inl (hAR hx)))
    · exact Algebra.subset_adjoin (LogCharts.LogBlowupPoints.isIntegral_laurentMonomial_of_mem_saturation hMD ha)
  have hSA' : S ∈ _root_.Desingularization.LogRegularModels.spec A' :=
    LogCharts.LogBlowupPoints.mem_spec_of_le_normalize hSP hch'.1 hSnorm hA'le (fun R' hR' hdom' => by
      have hA'R' : A' ≤ R' := le_of_mem_spec_aux hR'
      have hRR' : R ≤ R' :=
        LogCharts.LogBlowupPoints.le_of_mem_spec_of_dominates hSP hRA (hAA'.trans hA'R') hRS hdom'
      rw [hDeq, Algebra.adjoin_le_iff]
      rintro x (hx | ⟨a, ha, rfl⟩)
      · exact hRR' hx
      · exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨a, hMQ' (le_sup_right (a := Q) (AddSubmonoid.subset_closure ha)), rfl⟩)))
  have hsubS : principalIdeal g S ⊆ ↑S := spanIn_subset S (Set.singleton_subset_iff.2 (hRS hg))
  have hgπ : principalIdeal g S = π S := hπS.symm
  have hNg : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (principalIdeal g) S := by
    unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hN ⊢
    rw [hgπ]
    exact hN
  have hny : ∀ l, y (b l) ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
    intro l
    have hyA : y (b l) ∈ A := hmA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b l, rfl⟩)))
    have hyξ : y (b l) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
      rw [hnuξ]
      exact Submodule.subset_span ⟨l, rfl⟩
    exact ⟨hRS (hAR hyA), fun hunitS => hyξ.2 (isUnitIn_mono_aux hSξ hunitS)⟩
  have hEg := hCF K (principalIdeal g) A' S r c₁ d c e Q' y W a₀ b hch' hSA' hsubS hNg hny
  have hE : ExtendsToLogCoordinates π S (fun l => y (b l)) := by
    unfold ExtendsToLogCoordinates at hEg ⊢
    rw [← hgπ]
    exact hEg
  have hξS : ξ ∈ _root_.Desingularization.LogRegularModels.spec S := by
    obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hSP
    exact h9 hξ hRS hSξ
  have hcl := hPE K π S ξ c (fun l => y (b l)) hS hE hξS hnuξ
  obtain ⟨C, b', hC, hCy⟩ := hE
  refine ⟨C, b', hC, ?_⟩
  rw [hcl]
  simp only [hCy]

end Desingularization.LogResolution.RegularSystemMonomials
