import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GeneratedOnChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalBlowupLargePower
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AwayLocalization
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.IntegralClosureProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
noncomputable section
open scoped BigOperators Pointwise
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart
section
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem mem_integralClosureIdeal_of_forall_mem_spec (hB : SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {A : Subalgebra vk.integer K} {X : Set K} {w : K}
    (h : ∀ R ∈ spec A, w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R X) : w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A X := by
  refine hI.val.2 fun V hV hAV => ?_
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre (hB.val hV).1 hAV
  exact hI.val.1 (h R hR) V hV hdom.1

theorem mem_integralClosureIdeal_of_le (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {A R : Subalgebra vk.integer K} (hAR : A ≤ R) {X : Set K} {w : K} (h : w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A X) :
    w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R X :=
  hI.val.2 fun V hV hRV => hI.val.1 h V hV (hAR.trans hRV)
end

section
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.LevelIdeals.BlowupCharts Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.PowerMultipliers
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
theorem adjoin_div_pow_integralClosure_le_normalizedBlowupChart (hB : SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {A : Subalgebra vk.integer K} {S : Set K} {a : K} (ha0 : a ≠ 0) (d : ℕ) :
    Algebra.adjoin vk.integer ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) ≤ normalizedBlowupChart A S a := by
  set A1 := Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a) '' S) with hA1
  have hAA1 : A ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨h, hh, rfl⟩)
  · show x ∈ Algebra.adjoin vk.integer {x | IsIntegral A1 x}
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A1) (x := ⟨x, hAA1 hx⟩))
  · show h / a ^ d ∈ Algebra.adjoin vk.integer {x | IsIntegral A1 x}
    refine Algebra.subset_adjoin (hB.normal_val.mpr fun O hO hle => ?_)
    have hS : ∀ s ∈ S, ∃ y ∈ O, s = a * y := fun s hs =>
      ⟨s / a, hle (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)), by field_simp⟩
    obtain ⟨y, hy, hxy⟩ := exists_eq_pow_mul_of_mem_span_pow (le_trans hAA1 hle) hS d ((hI.val.mp hh) O hO (le_trans hAA1 hle))
    rw [hxy, mul_div_cancel_left₀ _ (pow_ne_zero _ ha0)]
    exact hy

theorem exists_forall_ge_normalizedBlowupChart_le_adjoin_div_pow (hB : SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) {A : Subalgebra vk.integer K} {S : Set K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hS : S.Finite) {a : K} (ha : a ∈ S) (ha0 : a ≠ 0) :
    ∃ e, ∀ d ≥ e, normalizedBlowupChart A S a ≤ Algebra.adjoin vk.integer ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := by
  set A1 := Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a) '' S) with hA1
  have hAA1 : A ≤ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfg : A1.FG := fg_adjoin_union_of_finite hA.1 (hS.image _)
  have hfr : IsFractionSubalgebra A1 := fun x => by
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA.2.1 x
    exact ⟨p, hAA1 hp, q, hAA1 hq, hq0, rfl⟩
  obtain ⟨-, T, hT, hTe⟩ := hNF hfg hfr
  have hz : ∀ z ∈ T, ∃ e, ∀ d ≥ e, z * a ^ d ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) :=
    fun z hzT => exists_mul_pow_mem_integralClosureIdeal ha ha0 (isIntegral_of_mem_normalization hB (by
      rw [← SetLike.mem_coe, hTe]; exact Submodule.subset_span hzT))
  choose! e he using hz
  refine ⟨max 1 (hT.toFinset.sup e), fun d hd => ?_⟩
  set B := Algebra.adjoin vk.integer ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) with hBdef
  have hAB : A ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hicl : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), x / a ^ d ∈ B :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hspan : ∀ x ∈ (Submodule.span A S ^ d : Submodule A K),
      x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) :=
    fun x hx => hI.span.2.2.1 (Submodule.subset_span hx)
  have hA1B : A1 ≤ B := Algebra.adjoin_le (by
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hAB hx
    · have h := Submodule.mul_mem_mul (Submodule.subset_span hs : s ∈ Submodule.span A S)
        (pow_mem_span_pow (A := A) ha (d - 1))
      rw [← pow_succ', show d - 1 + 1 = d by omega] at h
      have := hicl _ (hspan _ h)
      have e2 : s / a = s * a ^ (d - 1) / a ^ d := by
        rw [show a ^ d = a * a ^ (d - 1) by rw [← pow_succ']; congr 1; omega]
        field_simp
      show s / a ∈ B
      rw [e2]; exact this)
  have hGensMemChart : ∀ z ∈ T, z ∈ B := fun z hzT => by
    have h := hicl _ (he z hzT d (le_trans (Finset.le_sup (hT.mem_toFinset.mpr hzT))
      (le_trans (le_max_right _ _) hd)))
    rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)] at h
  intro x hx
  have hx' : x ∈ span A1 T := by rw [← hTe]; exact hx
  unfold span at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz => exact hGensMemChart z hz
  | zero => exact B.zero_mem
  | add _ _ _ _ h h' => exact B.add_mem h h'
  | smul c x _ h => exact B.mul_mem (hA1B c.2) h

theorem eventuallyBlowupChartEqAdjoinIntegralClosurePow_of_normalizationFinite (hB : SpecLocalizationProperties vk) (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.EventuallyBlowupChartEqAdjoinIntegralClosurePow vk K := by
  intro A S hA hS _
  have key : ∀ a, ∃ e, a ∈ S → a ≠ 0 → ∀ d ≥ e, normalizedBlowupChart A S a ≤ Algebra.adjoin vk.integer ((A : Set K) ∪
      (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)) := fun a => by
    by_cases h : a ∈ S ∧ a ≠ 0
    · obtain ⟨e, he⟩ := exists_forall_ge_normalizedBlowupChart_le_adjoin_div_pow hB hI hNF hA hS h.1 h.2
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using key
  refine ⟨hS.toFinset.sup e, fun d hd a ha ha0 => le_antisymm
    (he a ha ha0 d (le_trans (Finset.le_sup (hS.mem_toFinset.mpr ha)) hd))
    (adjoin_div_pow_integralClosure_le_normalizedBlowupChart hB hI ha0 d)⟩
end

section
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
theorem exists_pow_mul_mem_residueImage_of_mem_normalization (hB : SpecLocalizationProperties vk) (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K') {O ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}
    (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hξ : ξ ∈ spec O) (hρ : IsResidueMap ξ ρ) (φ : ξ) (hφO : (φ : K) ∈ O)
    (hφ : IsUnitIn ξ (φ : K)) (hnorm : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R (φ : K) → IsNormal (residueImage ρ R)) :
    ∃ t : ℕ, ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O), ρ φ ^ t * z ∈ residueImage ρ O := by
  have hOξ := Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.le_of_mem_spec hξ
  obtain ⟨_, T, hTf, hT⟩ := hNF (residueImage_fg ρ hOξ hO.1) (isFractionSubalgebra_residueImage hB hξ hρ)
  have hφbar : ρ φ ∈ residueImage ρ O := mem_residueImage_iff.2 ⟨φ, hφO, rfl⟩
  have key : ∀ τ ∈ T, ∃ n : ℕ, ρ φ ^ n * τ ∈ residueImage ρ O := by
    intro τ hτ
    have hτN : τ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O) := by
      rw [← SetLike.mem_coe, hT]; exact Submodule.subset_span hτ
    have hint := Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.isIntegral_of_mem_normalization hB hτN
    obtain ⟨n, hn⟩ := exists_pow_mem_span_of_forall_isUnitIn hB hO (φ := (φ : K)) hφO hφ.2.1
      (S := {a | ∃ h : a ∈ ξ, a ∈ O ∧ ρ ⟨a, h⟩ * τ ∈ residueImage ρ O}) (by
      intro R hR hRφ
      by_cases hc : ∃ i ∈ O, ¬ IsUnitIn ξ i ∧ IsUnitIn R i
      · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
        refine ⟨i, ⟨hOξ hiO, hiO, ?_⟩, hiR⟩
        rw [residueMap_eq_zero_of_not_isUnitIn hρ (b := ⟨i, hOξ hiO⟩) hiξ, zero_mul]; exact Subalgebra.zero_mem _
      · push_neg at hc
        have hRξ := le_of_forall_not_isUnitIn hB hR hOξ (fun i hi h1 h2 => hc i hi h1 h2)
        have hτR : τ ∈ residueImage ρ R :=
          hnorm R hR hRξ hRφ τ (isIntegral_of_le hB (residueImage_mono (Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.le_of_mem_spec hR)) hint)
        obtain ⟨w, hwR, hwτ⟩ := mem_residueImage_iff.1 hτR
        obtain ⟨a, haO, b, hbO, hbU, hwab⟩ := (hB.spec_iff.1 hR).2.2 w hwR
        refine ⟨b, ⟨hOξ hbO, hbO, ?_⟩, hbU⟩
        have hbξ : IsUnitIn ξ b := isUnitIn_of_le hRξ hbU
        have e := residueMap_div hρ (a := ⟨a, hOξ haO⟩) (b := ⟨b, hOξ hbO⟩) hbξ hwab
        rw [← hwτ, e, mul_div_cancel₀ _ (residueMap_ne_zero_of_isUnitIn hρ (b := ⟨b, hOξ hbO⟩) hbξ)]
        exact mem_residueImage_iff.2 ⟨_, haO, rfl⟩)
    obtain ⟨h, hρn⟩ := forall_mem_span_mul_mem_residueImage hOξ τ _ hn
    refine ⟨n, ?_⟩
    have : ρ ⟨(φ : K) ^ n, h⟩ = ρ φ ^ n := by rw [← map_pow]; rfl
    rwa [this] at hρn
  choose! nf hnf using key
  refine ⟨hTf.toFinset.sup nf, fun z hz => ?_⟩
  rw [← SetLike.mem_coe, hT] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have hle : nf x ≤ hTf.toFinset.sup nf := Finset.le_sup (hTf.mem_toFinset.2 hx)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hφbar _) (hnf x hx)
  | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ a b => rw [mul_add]; exact Subalgebra.add_mem _ a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact Subalgebra.mul_mem _ r.2 hx

theorem preimageChartIntegralClosure_spec (hI : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K') {O ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ)
    {φ : ξ} (hφO : (φ : K) ∈ O) (hφ : IsUnitIn ξ (φ : K)) {S : Set K'}
    (hNn : IsNormal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O))) (hSN : S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O))
    (hφS : ρ φ ∈ radical (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S) {t0 : ℕ}
    (ht0 : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O), ρ φ ^ t0 * z ∈ residueImage ρ O) {s d : ℕ} (hs : t0 + 1 ≤ s) :
    preimageChartIntegralClosure O ρ φ S s d ⊆ O ∧
    (∀ f ∈ preimageChartIntegralClosure O ρ φ S s d, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ((Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S ^ d :
        Submodule (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) K') : Set K')) ∧
    (∀ h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) ((Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) S ^ d :
        Submodule (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) K') : Set K'), ρ φ ^ s * h ∈ residueImage ρ O ∧
      ∃ f ∈ preimageChartIntegralClosure O ρ φ S s d, ∃ hf : f ∈ ξ, ρ ⟨f, hf⟩ = ρ φ ^ s * h) ∧
    (∀ f ∈ preimageChartIntegralClosure O ρ φ S s d, ∃ u ∈ O, f - φ * u ∈ nonunitsIn ξ) ∧
    (∃ n, (φ : K) ^ n ∈ preimageChartIntegralClosure O ρ φ S s d) ∧
    (∀ f ∈ O, f ∈ nonunitsIn ξ → f ∈ preimageChartIntegralClosure O ρ φ S s d) := by
  set N := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)
  set ICL := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal N ((Submodule.span N S ^ d : Submodule N K') : Set K')
  have hρφ : ρ φ ≠ 0 := residueMap_ne_zero_of_isUnitIn hρ hφ
  have hρφs : ρ φ ^ s ≠ 0 := pow_ne_zero _ hρφ
  have hφbar : ρ φ ∈ residueImage ρ O := mem_residueImage_iff.2 ⟨φ, hφO, rfl⟩
  have hpowN : ((Submodule.span N S ^ d : Submodule N K') : Set K') ⊆ N := fun z hz =>
    mem_of_mem_one_submodule (pow_le_one_of_le_one (Submodule.span_le.2 fun f hf => mem_one_submodule_of_mem (hSN hf)) d hz)
  have hICL : ICL ⊆ N := fun z hz => (hI.sub hNn hpowN hz).1
  have hcond : ∀ m ≥ t0, ∀ h ∈ N, ρ φ ^ m * h ∈ residueImage ρ O := by
    intro m hm h hh
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hφbar _) (ht0 h hh)
  have hmem : ∀ {f : K} (hf : f ∈ ξ), f ∈ O → ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL → f ∈ preimageChartIntegralClosure O ρ φ S s d :=
    fun hf hfO h => ⟨hfO, fun _ => h⟩
  have h0ICL : (0 : K') ∈ ICL := hI.span.2.2.1 (Submodule.zero_mem _)
  refine ⟨fun f hf => hf.1, fun f hf h => hf.2 h, fun h hh => ?_, fun f hf => ?_, ?_, fun f hfO hfN => ?_⟩
  · have h1 := hcond s (by omega) h (hICL hh)
    refine ⟨h1, ?_⟩
    obtain ⟨w, hwO, hw⟩ := mem_residueImage_iff.1 h1
    refine ⟨w, hmem w.2 hwO ?_, w.2, hw⟩
    rw [hw, mul_div_cancel_left₀ _ hρφs]; exact hh
  · have hf' := hf.2 (hOξ hf.1)
    have h1 := hcond (s - 1) (by omega) _ (hICL hf')
    obtain ⟨w, hwO, hw⟩ := mem_residueImage_iff.1 h1
    refine ⟨w, hwO, ?_⟩
    have := sub_mem_nonunitsIn_of_residueMap_eq hρ (a := ⟨f, hOξ hf.1⟩) (b := φ * w) (by
      rw [map_mul, hw, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s),
        mul_div_cancel₀ _ hρφs])
    simpa using this
  · obtain ⟨_, m, hm⟩ := hφS
    refine ⟨s + m * d, hmem (ξ.pow_mem φ.2 _) (O.pow_mem hφO _) ?_⟩
    have e1 : ρ ⟨(φ : K) ^ (s + m * d), ξ.pow_mem φ.2 _⟩ = ρ φ ^ (s + m * d) := by
      rw [← map_pow]; rfl
    rw [e1, pow_add, mul_div_cancel_left₀ _ hρφs, pow_mul]
    exact hI.span.2.2.1 (Submodule.subset_span (Submodule.pow_mem_pow _ hm d))
  · refine hmem (hOξ hfO) hfO ?_
    rw [residueMap_eq_zero_of_not_isUnitIn hρ (b := ⟨f, hOξ hfO⟩) hfN.2, zero_div]; exact h0ICL
end

section
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

private theorem inv_mem_away (A : Subalgebra vk.integer K) (f : K) : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)
private theorem away_le_of_inv_mem {A C : Subalgebra vk.integer K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (by rintro x (hx | rfl); exacts [h hx, hf])
private theorem away_fg {A : Subalgebra vk.integer K} (hA : A.FG) (f : K) : (away A f).FG := by
  classical
  obtain ⟨t, ht⟩ := hA
  refine ⟨t ∪ {f⁻¹}, le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_away A f (ht ▸ Algebra.subset_adjoin h)
    · rw [Finset.mem_singleton.1 h]; exact inv_mem_away A f
  · rintro x (hx | rfl)
    · have h1 : Algebra.adjoin vk.integer (t : Set K) ≤ Algebra.adjoin vk.integer ((t ∪ {f⁻¹} : Finset K) : Set K) :=
        Algebra.adjoin_mono (by intro y hy; exact Finset.mem_coe.2 (Finset.mem_union_left _ hy))
      exact h1 (ht ▸ hx)
    · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
private theorem isFractionSubalgebra_of_le {A B : Subalgebra vk.integer K} (h : A ≤ B) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra B := fun x => by
  obtain ⟨a, ha, b, hb, h0, rfl⟩ := hA x; exact ⟨a, h ha, b, h hb, h0, rfl⟩

private theorem inv_left_eq_inv_mul_pow_mul_mul {a b : K} (m : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ = (a * (a ^ m * b))⁻¹ * (a ^ m * b) := by
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) hb), mul_one]
private theorem inv_right_eq_inv_mul_pow_mul_mul_pow_succ {a b : K} (m : ℕ) (ha : a ≠ 0) : b⁻¹ = (a * (a ^ m * b))⁻¹ * a ^ (m + 1) := by
  have : a * (a ^ m * b) = a ^ (m + 1) * b := by ring
  rw [this, mul_inv, mul_comm (a ^ (m + 1))⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
private theorem inv_mul_pow_mul_eq_inv_pow_succ_mul_inv {a b : K} (m : ℕ) : (a * (a ^ m * b))⁻¹ = a⁻¹ ^ (m + 1) * b⁻¹ := by
  have : a * (a ^ m * b) = a ^ (m + 1) * b := by ring
  rw [this, mul_inv, inv_pow]

set_option maxHeartbeats 850000 in
theorem logMonomialsLinearIndependent_and_exists_etale_chart (hB : SpecLocalizationProperties vk) (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hU : EtaleOfFormallyUnramifiedInjective vk) {r n : ℕ} {Q : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {w : Fin n → K}
    {B C : Subalgebra vk.integer K} (hC : C.FG) (hCf : IsFractionSubalgebra C) (hBC : B ∈ spec C)
    (hPB : monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K) ≤ B)
    (hUn : @Algebra.FormallyUnramified (monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K)) B _ _ (Subalgebra.inclusion hPB).toRingHom.toAlgebra)
    (hPfg : (monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K)).FG)
    (hNor : LogMonomialsLinearIndependent (k := k) e Q w (Fin.elim0 : Fin 0 → K) → IsIntegrallyClosed (monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K)))
    (htr : Algebra.trdeg k K = ((r + n : ℕ) : Cardinal.{u})) :
    LogMonomialsLinearIndependent (k := k) e Q w (Fin.elim0 : Fin 0 → K) ∧ ∃ A₁ : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A₁ ∧
      (∃ h : monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K) ≤ A₁, IsEtaleInclusion (monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K)) A₁ h) ∧
      B ∈ spec A₁ ∧ spec A₁ ⊆ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization C) := by
  classical
  set P := monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K) with hPdef
  have hCB : C ≤ B := ((hB.spec_iff.1 hBC).2).1
  have hBf : IsFractionSubalgebra B := isFractionSubalgebra_of_le hCB hCf
  have hEss : ∀ {C' : Subalgebra vk.integer K}, C'.FG → B ∈ spec C' → Algebra.EssFiniteType vk.integer B := by
    intro C' hC' hBC'
    have hle : C' ≤ B := ((hB.spec_iff.1 hBC').2).1
    obtain ⟨p, hpP, -, -, hIsLoc⟩ := hB.atPrime hle hBC'
    let _ : Algebra C' B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have : IsLocalization.AtPrime B p := hIsLoc
    have : Algebra.FiniteType vk.integer C' := (Subalgebra.fg_iff_finiteType C').1 hC'
    have : Algebra.EssFiniteType C' B := Algebra.EssFiniteType.of_isLocalization B p.primeCompl
    have : IsScalarTower vk.integer C' B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Algebra.EssFiniteType.comp vk.integer C' B
  let _ : Algebra P B := (Subalgebra.inclusion hPB).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified P B := hUn
  have : IsFractionRing B K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hBf
  have : Algebra.FormallyUnramified B K := Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors B)
  have : IsScalarTower P B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P B K
  have : Algebra.EssFiniteType vk.integer B := hEss hC hBC
  have : Algebra.EssFiniteType B K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors B)
  have hoK : Algebra.EssFiniteType vk.integer K := Algebra.EssFiniteType.comp vk.integer B K
  have hind : LogMonomialsLinearIndependent (k := k) e Q w (Fin.elim0 : Fin 0 → K) := by
    set x : Fin r ⊕ Fin n ⊕ Fin 0 → K := Sum.elim (fun i => (e i : K)) (Sum.elim w (Fin.elim0 : Fin 0 → K))
    set E := IntermediateField.adjoin k (Set.range x)
    have hPE : P ≤ E.toSubalgebra.restrictScalars vk.integer :=
      monoidTermAlgebra_le _ _ _ _ _ (fun q _ => E.mul_mem (E.algebraMap_mem q.1) (laurentMonomial_mem_adjoin e w (Fin.elim0 : Fin 0 → K) q.2))
        (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inl i))))
        (fun i => i.elim0)
    let _ : Algebra P E := ((algebraMap P K).codRestrict E fun z => hPE z.2).toAlgebra
    have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyUnramified E K := Algebra.FormallyUnramified.of_restrictScalars P E K
    have : IsScalarTower vk.integer E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp vk.integer E K
    have hsep : Algebra.IsSeparable E K := (Algebra.FormallyUnramified.iff_isSeparable E K).1 inferInstance
    have halg : Algebra.IsAlgebraic E K := inferInstance
    have h0 : Algebra.trdeg E K = 0 := by rw [trdeg_eq_zero_iff]; exact halg
    have hE := trdeg_add_eq (R := k) (S := E) (A := K)
    rw [h0, add_zero] at hE
    have hcard : Fintype.card (Fin r ⊕ Fin n ⊕ Fin 0) = r + n := by simp [Fintype.card_sum]
    have hai : AlgebraicIndependent k x := by
      refine algebraicIndependent_of_trdeg_le_trdeg_adjoin x (by rw [hcard]; exact htr) ?_
      rw [hcard, hE, htr]
    exact logMonomialsLinearIndependent_of_algebraicIndependent e Q w (Fin.elim0 : Fin 0 → K) hai
  refine ⟨hind, ?_⟩
  have hPn : IsIntegrallyClosed P := hNor hind
  obtain ⟨T, hTf, hT⟩ := (Subalgebra.fg_def).1 hPfg
  have hGensMemChart : T ⊆ B := fun t ht => hPB (hT ▸ Algebra.subset_adjoin ht)
  obtain ⟨f₁, hf₁C, hf₁U, hTf₁⟩ := hB.spread hBC hTf hGensMemChart
  set C₁ := away C f₁ with hC₁
  have hPC₁ : P ≤ C₁ := by rw [← hT]; exact Algebra.adjoin_le hTf₁
  have hC₁B : C₁ ≤ B := away_le_of_inv_mem hCB hf₁U.2.2
  have hC₁fg : C₁.FG := away_fg hC f₁
  have hBC₁ : B ∈ spec C₁ := hB.mid hBC (le_away C f₁) hC₁B
  obtain ⟨p, hpP, hp, -, hIsLoc⟩ := hB.atPrime hC₁B hBC₁
  let _ : Algebra P C₁ := (Subalgebra.inclusion hPC₁).toRingHom.toAlgebra
  let _ : Algebra C₁ B := (Subalgebra.inclusion hC₁B).toRingHom.toAlgebra
  have : IsScalarTower P C₁ B := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower vk.integer P C₁ := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType vk.integer C₁ := (Subalgebra.fg_iff_finiteType C₁).1 hC₁fg
  have : Algebra.FiniteType P C₁ := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P C₁
  have : IsLocalization.AtPrime B p := hIsLoc
  let eq1 : Localization.AtPrime p ≃ₐ[P] B :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B).restrictScalars P
  have : Algebra.IsUnramifiedAt P p := Algebra.FormallyUnramified.of_equiv eq1.symm
  obtain ⟨f, hfp, hfU⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := P) p
  have hfB : IsUnitIn B (f : K) := by
    have := (hp f).not.1 hfp; exact not_not.1 this
  have hf0 : (f : K) ≠ 0 := hfB.2.1
  set A₁ := away C₁ (f : K) with hA₁
  have hPA₁ : P ≤ A₁ := hPC₁.trans (le_away C₁ (f : K))
  let _ : Algebra C₁ A₁ := (Subalgebra.inclusion (le_away C₁ (f : K))).toRingHom.toAlgebra
  let _ : Algebra P A₁ := (Subalgebra.inclusion hPA₁).toRingHom.toAlgebra
  have : IsScalarTower P C₁ A₁ := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsLocalization.Away f A₁ := isLocalization_away hB f hf0
  let eq2 : Localization.Away f ≃ₐ[P] A₁ :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) A₁).restrictScalars P
  have : Algebra.FormallyUnramified P A₁ := Algebra.FormallyUnramified.of_equiv eq2
  have : Algebra.FiniteType vk.integer P := (Subalgebra.fg_iff_finiteType P).1 hPfg
  have hA₁fg : A₁.FG := away_fg hC₁fg _
  have : Algebra.FiniteType vk.integer A₁ := (Subalgebra.fg_iff_finiteType A₁).1 hA₁fg
  have : IsScalarTower vk.integer P A₁ := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType P A₁ := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P A₁
  have hinj : Function.Injective (algebraMap P A₁) := Subalgebra.inclusion_injective _
  have hEt : Algebra.Etale P A₁ := hU P A₁ hinj inferInstance
  have hA₁f : IsFractionSubalgebra A₁ := isFractionSubalgebra_of_le ((le_away C f₁).trans (le_away C₁ (f : K))) hCf
  have : IsScalarTower vk.integer P K := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.EssFiniteType P K := Algebra.EssFiniteType.of_comp vk.integer P K
  have : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).2 Subtype.val_injective
  have hPKalg : Algebra.IsAlgebraic P K := isAlgebraic_of_formallyUnramified P K
  have : IsScalarTower P A₁ K := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.IsAlgebraic P A₁ := ⟨fun a => (isAlgebraic_algebraMap_iff (A := K) Subtype.val_injective).1 (hPKalg.isAlgebraic (a : K))⟩
  have hA₁ic : IsIntegrallyClosed A₁ := Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.isIntegrallyClosed_of_etale P A₁
  have : IsFractionRing A₁ K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hA₁f
  have hA₁n : IsNormal A₁ := fun x hx => by
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).1 hA₁ic hx
    rw [← ha]; exact a.2
  have hA₁B : A₁ ≤ B := away_le_of_inv_mem hC₁B hfB.2.2
  have hBA₁ : B ∈ spec A₁ := hB.mid hBC₁ (le_away C₁ (f : K)) hA₁B
  refine ⟨A₁, ⟨hA₁fg, hA₁f, hA₁n⟩, ⟨hPA₁, hEt⟩, hBA₁, ?_⟩
  have hf₁0 : f₁ ≠ 0 := hf₁U.2.1
  obtain ⟨m, hm⟩ := (hB.mem_away hf₁C hf₁0).1 f.2
  set N := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization C with hN
  have hNc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart N := (hNF hC hCf).1
  have hCN : C ≤ N := fun x hx => Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (R := C) (x := ⟨x, hx⟩))
  set h := f₁ * (f₁ ^ m * (f : K)) with hh
  have hhC : h ∈ C := C.mul_mem hf₁C hm
  have hh0 : h ≠ 0 := mul_ne_zero hf₁0 (mul_ne_zero (pow_ne_zero _ hf₁0) hf0)
  have hNA₁ : N ≤ A₁ := Algebra.adjoin_le fun x hx =>
    hA₁n x (HomogeneousComponents.isIntegral_of_le ((le_away C f₁).trans (le_away C₁ (f : K))) hx)
  have heq : A₁ = away N h := by
    apply le_antisymm
    · refine away_le_of_inv_mem (away_le_of_inv_mem (hCN.trans (le_away N h)) ?_) ?_
      · have : f₁⁻¹ = h⁻¹ * (f₁ ^ m * (f : K)) := inv_left_eq_inv_mul_pow_mul_mul m hf₁0 hf0
        rw [this]; exact (away N h).mul_mem (inv_mem_away N h) (le_away N h (hCN hm))
      · have : (f : K)⁻¹ = h⁻¹ * f₁ ^ (m + 1) := inv_right_eq_inv_mul_pow_mul_mul_pow_succ m hf₁0
        rw [this]; exact (away N h).mul_mem (inv_mem_away N h) (le_away N h (hCN (C.pow_mem hf₁C _)))
    · refine away_le_of_inv_mem hNA₁ ?_
      have : h⁻¹ = f₁⁻¹ ^ (m + 1) * (f : K)⁻¹ := inv_mul_pow_mul_eq_inv_pow_succ_mul_inv m
      rw [this]
      exact A₁.mul_mem (A₁.pow_mem (le_away C₁ (f : K) (inv_mem_away C f₁)) _) (inv_mem_away C₁ (f : K))
  rw [heq, (hB.away_chart hNc (hCN hhC) hh0).2]
  exact fun R hR => hR.1
end
end Desingularization.SemistableReduction.LevelIdeals.DilatationInBlowupChart
