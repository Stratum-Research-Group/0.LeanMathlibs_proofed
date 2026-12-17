import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianFunctionsAndShiftedPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussTupleIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ne_zero_of_norm_apply_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (σ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {q : B} (h : ‖σ₀ q‖ = 1) : (q : Ω) ≠ 0 := by
  intro e
  have e' : q = 0 := Subtype.ext e
  rw [e', map_zero, norm_zero] at h
  exact zero_ne_one h

theorem norm_apply_mul_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (σ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) {q q' : B} (h : ‖σ₀ q‖ = 1) (h' : ‖σ₀ q'‖ = 1) :
    ‖σ₀ (q * q')‖ = 1 := by
  rw [map_mul, norm_mul, h, h', one_mul]

theorem norm_map_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (σ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : ‖σ₀ 1‖ = 1 := by
  rw [map_one, norm_one]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def localizationAtUnitNorm (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (σ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω where
  carrier := {f | ∃ p q : B, ‖σ₀ q‖ = 1 ∧ f = (p : Ω) / q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', norm_apply_mul_eq_one σ₀ hq hq', by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', norm_apply_mul_eq_one σ₀ hq hq', by
      rw [div_add_div _ _ (ne_zero_of_norm_apply_eq_one σ₀ hq) (ne_zero_of_norm_apply_eq_one σ₀ hq')]
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]⟩
  algebraMap_mem' c := ⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B c, 1, norm_map_one σ₀, by simp⟩

variable {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {σ₀ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}

theorem mem_localizationAtUnitNorm {f : Ω} : f ∈ localizationAtUnitNorm B σ₀ ↔ ∃ p q : B, ‖σ₀ q‖ = 1 ∧ f = (p : Ω) / q := Iff.rfl

theorem le_localizationAtUnitNorm : B ≤ localizationAtUnitNorm B σ₀ := fun f hf => ⟨⟨f, hf⟩, 1, norm_map_one σ₀, by simp⟩

theorem localizationAtUnitNorm_le_centerSubalgebra (hle : ∀ q : B, ‖(q : Ω)‖ ≤ 1) (hsm : ∀ q : B, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) :
    localizationAtUnitNorm B σ₀ ≤ localizationAtCenterSubalgebra (normValuation Ω) B := by
  rintro _ ⟨p, q, hq, rfl⟩
  have h1 : ‖(q : Ω)‖ = 1 := le_antisymm (hle q) (not_lt.1 fun h => (hsm q h).ne hq)
  exact ⟨p, p.2, q, q.2, normValuation_eq_one_iff.2 h1, rfl⟩

theorem isIntegrallyClosed_localizationAtUnitNorm [IsIntegrallyClosed B] : IsIntegrallyClosed (localizationAtUnitNorm B σ₀) := by
  let _ : Algebra B (localizationAtUnitNorm B σ₀) := (Subalgebra.inclusion le_localizationAtUnitNorm).toRingHom.toAlgebra
  let M : Submonoid B :=
    { carrier := {q | ‖σ₀ q‖ = 1}
      mul_mem' := fun {x y} hx hy => norm_apply_mul_eq_one σ₀ hx hy
      one_mem' := norm_map_one σ₀ }
  have hM : M ≤ nonZeroDivisors B := fun h hh => mem_nonZeroDivisors_of_ne_zero (by
    rintro rfl
    exact ne_zero_of_norm_apply_eq_one σ₀ (q := 0) hh rfl)
  have : IsLocalization M (localizationAtUnitNorm B σ₀) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · have hy : ‖σ₀ (y : B)‖ = 1 := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, 1, (y : B), hy, by simp⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ (ne_zero_of_norm_apply_eq_one σ₀ hy))
    · obtain ⟨p, q, hq, hz⟩ := mem_localizationAtUnitNorm.1 z.2
      refine ⟨(p, ⟨q, hq⟩), Subtype.ext ?_⟩
      change (z : Ω) * q = p
      rw [hz, div_mul_cancel₀ _ (ne_zero_of_norm_apply_eq_one σ₀ hq)]
    · have : (x : Ω) = y := congrArg (fun t : localizationAtUnitNorm B σ₀ => (t : Ω)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAtUnitNorm B σ₀) M hM

theorem exists_extension_localizationAtUnitNorm (σ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hσ : ∀ q : B, ‖σ₀ q‖ = 1 → σ q ≠ 0) :
    ∃ σ' : localizationAtUnitNorm B σ₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, ∀ (p q : B) (f : localizationAtUnitNorm B σ₀), ‖σ₀ q‖ = 1 → (f : Ω) = p / q → σ' f = σ p / σ q := by
  classical
  have wd : ∀ {p q p' q' : B}, ‖σ₀ q‖ = 1 → ‖σ₀ q'‖ = 1 → (p : Ω) / q = (p' : Ω) / q' →
      σ p / σ q = σ p' / σ q' := by
    intro p q p' q' hq hq' he
    rw [div_eq_div_iff (ne_zero_of_norm_apply_eq_one σ₀ hq) (ne_zero_of_norm_apply_eq_one σ₀ hq')] at he
    rw [div_eq_div_iff (hσ q hq) (hσ q' hq'), ← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext he
  let V : localizationAtUnitNorm B σ₀ → Ω := fun f =>
    σ (Classical.choose (mem_localizationAtUnitNorm.1 f.2)) / σ (Classical.choose (Classical.choose_spec (mem_localizationAtUnitNorm.1 f.2)))
  have hV : ∀ (p q : B) (f : localizationAtUnitNorm B σ₀), ‖σ₀ q‖ = 1 → (f : Ω) = p / q → V f = σ p / σ q := by
    intro p q f hq hf
    have hs := Classical.choose_spec (Classical.choose_spec (mem_localizationAtUnitNorm.1 f.2))
    exact wd hs.1 hq (hs.2.symm.trans hf)
  have e1 := norm_map_one σ₀
  let P : localizationAtUnitNorm B σ₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 e1 (by simp), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := mem_localizationAtUnitNorm.1 f.2
        obtain ⟨pg, qg, hqg, hg⟩ := mem_localizationAtUnitNorm.1 g.2
        rw [hV pf qf f hqf hf, hV pg qg g hqg hg, hV (pf * pg) (qf * qg) (f * g) (norm_apply_mul_eq_one σ₀ hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, Subalgebra.coe_mul, Subalgebra.coe_mul,
            div_mul_div_comm]), map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        rw [hV 0 1 0 e1 (by simp), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := mem_localizationAtUnitNorm.1 f.2
        obtain ⟨pg, qg, hqg, hg⟩ := mem_localizationAtUnitNorm.1 g.2
        rw [hV pf qf f hqf hf, hV pg qg g hqg hg, hV (pf * qg + qf * pg) (qf * qg) (f + g)
          (norm_apply_mul_eq_one σ₀ hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne_zero_of_norm_apply_eq_one σ₀ hqf) (ne_zero_of_norm_apply_eq_one σ₀ hqg)]
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]),
          div_add_div _ _ (hσ qf hqf) (hσ qg hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B c) 1 _ e1 (by simp), map_one, div_one, AlgHom.commutes] }
  exact ⟨P, hV⟩

theorem isAdmissiblePoint_normLtOneIdeal_of_norm_le_one (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (h1 : ∀ f, ‖χ f‖ ≤ 1)
    (h2 : ∀ f : A, ‖(f : Ω)‖ < 1 → ‖χ f‖ < 1) : ValuationAtlases.IsAdmissiblePoint (ShiftedParameters.normLtOneIdeal A) (χ : A →+* Ω) := by
  refine ⟨fun f => h1 f, fun a ha => ?_⟩
  change ‖χ a‖ < 1
  refine Submodule.span_induction (p := fun a _ => ‖χ a‖ < 1) (fun x hx => h2 x hx) (by simp)
    (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) ha
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖χ c‖ * ‖χ x‖ ≤ 1 * ‖χ x‖ := mul_le_mul_of_nonneg_right (h1 c) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem norm_le_one_and_isAdmissiblePoint_of_extension (hle : ∀ q : B, ‖(q : Ω)‖ ≤ 1) (hsm : ∀ q : B, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1)
    (σ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hσle : ∀ q, ‖σ q‖ ≤ 1) (hσsm : ∀ q : B, ‖(q : Ω)‖ < 1 → ‖σ q‖ < 1)
    (hσu : ∀ q : B, ‖σ₀ q‖ = 1 → ‖σ q‖ = 1) (σ' : localizationAtUnitNorm B σ₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hσ' : ∀ (p q : B) (f : localizationAtUnitNorm B σ₀), ‖σ₀ q‖ = 1 → (f : Ω) = p / q → σ' f = σ p / σ q) :
    (∀ f, ‖σ' f‖ ≤ 1) ∧ ValuationAtlases.IsAdmissiblePoint (ShiftedParameters.normLtOneIdeal (localizationAtUnitNorm B σ₀)) (σ' : localizationAtUnitNorm B σ₀ →+* Ω) := by
  have b : ∀ f, ‖σ' f‖ ≤ 1 := fun f => by
    obtain ⟨p, q, hq, hf⟩ := mem_localizationAtUnitNorm.1 f.2
    rw [hσ' p q f hq hf, norm_div, hσu q hq, div_one]
    exact hσle p
  refine ⟨b, isAdmissiblePoint_normLtOneIdeal_of_norm_le_one _ σ' b fun f hfn => ?_⟩
  obtain ⟨p, q, hq, hf⟩ := mem_localizationAtUnitNorm.1 f.2
  have hq1 : ‖(q : Ω)‖ = 1 := le_antisymm (hle q) (not_lt.1 fun h => (hsm q h).ne hq)
  rw [hf, norm_div, hq1, div_one] at hfn
  rw [hσ' p q f hq hf, norm_div, hσu q hq, div_one]
  exact hσsm p hfn

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility
