import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra
namespace ToricSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}

theorem evalFraction_algebraMap {γ : k} (hγ : γ ≠ 0) :
    IsFractionNonvanishingAt π (algebraMap k Ω γ) ∧ evalFraction π (algebraMap k Ω γ) = algebraMap k Ω γ := by
  by_cases h : normValuation Ω (algebraMap k Ω γ) ≤ 1
  · let c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) := ⟨γ, h⟩
    have e : ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R c : C.R) : Ω) = algebraMap k Ω γ := rfl
    refine ⟨e ▸ isFractionNonvanishingAt_coe (π := π) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R c), ?_⟩
    rw [← e, evalFraction_coe, AlgHom.commutes]; rfl
  · have h' : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
    let c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) := ⟨γ⁻¹, h'⟩
    set b : C.R := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R c with hb
    have hbΩ : (b : Ω) = algebraMap k Ω γ⁻¹ := rfl
    have hπb : π b = algebraMap k Ω γ⁻¹ := by rw [hb, AlgHom.commutes]; rfl
    have hb0 : π b ≠ 0 := by rw [hπb]; exact (_root_.map_ne_zero _).2 (inv_ne_zero hγ)
    have hs : algebraMap k Ω γ = ((1 : C.R) : Ω) / (b : Ω) := by
      rw [hbΩ, map_inv₀, OneMemClass.coe_one, one_div, inv_inv]
    exact ⟨⟨1, b, hb0, hs⟩, by rw [evalFraction_eq_div hb0 hs, map_one, hπb, map_inv₀, one_div, inv_inv]⟩

theorem evalFraction_algebraMap_mul_laurentMonomial (hπ : IsCentredPoint C.R C.x π) {γ : k} (hγ : γ ≠ 0) (a : Fin C.r → ℤ) :
    IsFractionNonvanishingAt π (algebraMap k Ω γ * laurentMonomial C.x a) ∧
      evalFraction π (algebraMap k Ω γ * laurentMonomial C.x a) = algebraMap k Ω γ * evalFraction π (laurentMonomial C.x a) := by
  obtain ⟨gc, vc⟩ := evalFraction_algebraMap (π := π) hγ
  obtain ⟨gm, vm⟩ := evalFraction_mul gc (evalFraction_laurentMonomial hπ a).1
  exact ⟨gm, by rw [vm, vc]⟩

theorem isInToricRing_algebraMap_mul_laurentMonomial (hπ : IsCentredPoint C.R C.x π) {γ : k} (hγ : γ ≠ 0) (a : Fin C.r → ℤ)
    (h1 : ‖algebraMap k Ω γ * laurentMonomial C.x a‖ < 1) : IsInToricRing π (algebraMap k Ω γ * laurentMonomial C.x a) := by
  obtain ⟨g, v⟩ := evalFraction_algebraMap_mul_laurentMonomial hπ hγ a
  have hv : ‖evalFraction π (algebraMap k Ω γ * laurentMonomial C.x a)‖ = ‖algebraMap k Ω γ * laurentMonomial C.x a‖ := by
    rw [v, norm_mul, norm_mul, norm_evalFraction_laurentMonomial hπ a]
  refine ⟨g, h1.le, by rw [hv]; exact h1.le, 0, by simpa using h1, ?_⟩
  simp only [map_zero, sub_zero]; rw [hv]; exact h1

theorem exists_complementCoord_eq_algebraMap_mul_laurentMonomial (C' : ValuationChart (normValuation Ω) K)
    (hx : ∀ i, ∃ (γ : k) (a : Fin C.r → ℤ), γ ≠ 0 ∧ C'.x i = algebraMap k Ω γ * laurentMonomial C.x a) :
    ∃ (γ : k) (a : Fin C.r → ℤ), γ ≠ 0 ∧ C'.x0 = algebraMap k Ω γ * laurentMonomial C.x a := by
  classical
  have hP : ∀ s : Finset (Fin C'.r), ∃ (γ : k) (b : Fin C.r → ℤ), γ ≠ 0 ∧
      ∏ i ∈ s, C'.x i = algebraMap k Ω γ * laurentMonomial C.x b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, by simp [laurentMonomial]⟩
    | @insert j s hj ih =>
      obtain ⟨γ, b, hγ, hb⟩ := ih
      obtain ⟨γ', a, hγ', ha⟩ := hx j
      refine ⟨γ' * γ, a + b, mul_ne_zero hγ' hγ, ?_⟩
      rw [Finset.prod_insert hj, hb, ha, laurentMonomial_add C.boundaryCoord_ne_zero, map_mul]; ring
  obtain ⟨Γ, B, hΓ, hB⟩ := hP Finset.univ
  refine ⟨C'.π / Γ, -B, div_ne_zero C'.pi_ne hΓ, ?_⟩
  have hm0 : laurentMonomial C.x B ≠ 0 := laurentMonomial_ne_zero C.boundaryCoord_ne_zero B
  have hΓ0 : algebraMap k Ω Γ ≠ 0 := (_root_.map_ne_zero _).2 hΓ
  have hp : C'.x0 * (algebraMap k Ω Γ * laurentMonomial C.x B) = algebraMap k Ω C'.π := by rw [← hB]; exact C'.prod_eq
  rw [laurentMonomial_neg, map_div₀, ← hp]
  field_simp

theorem chartRing_sup_adjoin_le_toricSubalgebra (hπ : IsCentredPoint C.R C.x π) (C' : ValuationChart (normValuation Ω) K)
    (hx : ∀ i, ∃ (γ : k) (a : Fin C.r → ℤ), γ ≠ 0 ∧ C'.x i = algebraMap k Ω γ * laurentMonomial C.x a)
    (hx0 : ∃ (γ : k) (a : Fin C.r → ℤ), γ ≠ 0 ∧ C'.x0 = algebraMap k Ω γ * laurentMonomial C.x a) :
    C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert C'.x0 (Set.range C'.x)) ≤ toricSubalgebra π hπ := by
  refine sup_le (fun r hr => isInToricRing_coe hπ ⟨r, hr⟩) (Algebra.adjoin_le ?_)
  rintro _ (rfl | ⟨i, rfl⟩)
  · obtain ⟨γ, a, hγ, ha⟩ := hx0
    have h1 : ‖C'.x0‖ < 1 := normValuation_lt_one_iff.1 C'.x0_mem.2
    show IsInToricRing π C'.x0
    rw [ha] at h1 ⊢
    exact isInToricRing_algebraMap_mul_laurentMonomial hπ hγ a h1
  · obtain ⟨γ, a, hγ, ha⟩ := hx i
    have h1 : ‖C'.x i‖ < 1 := normValuation_lt_one_iff.1 (C'.x_mem i).2
    show IsInToricRing π (C'.x i)
    rw [ha] at h1 ⊢
    exact isInToricRing_algebraMap_mul_laurentMonomial hπ hγ a h1

theorem isFractionNonvanishingAt_of_mem_localizationAtCenter (hπ : IsCentredPoint C.R C.x π) {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hS : S ≤ toricSubalgebra π hπ) {f : Ω} (hf : f ∈ localizationAtCenter (normValuation Ω) S) :
    IsFractionNonvanishingAt π f ∧ ‖evalFraction π f‖ ≤ 1 ∧ (‖f‖ < 1 → ‖evalFraction π f‖ < 1) ∧
      ((∀ r : C.R, ‖π r - r‖ < 1) → ‖evalFraction π f - f‖ < 1) := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨gg, ng, vg, rg, hrg, hvrg⟩ := hS hg
  obtain ⟨gh, nh, vh, rh, hrh, hvrh⟩ := hS hh
  have hh1' : ‖h‖ = 1 := normValuation_eq_one_iff.1 hh1
  have hrh1 : ‖(rh : Ω)‖ = 1 := by rw [norm_eq_of_norm_sub_lt (by rw [hh1']; exact hrh), hh1']
  have hprh := norm_apply_eq_one_of_norm_eq_one hπ rh hrh1
  have hvh1 : ‖evalFraction π h‖ = 1 := by
    rw [norm_eq_of_norm_sub_lt (a := π rh) (by rw [norm_sub_rev, hprh]; exact hvrh), hprh]
  have hvh0 : evalFraction π h ≠ 0 := by intro h0; rw [h0, norm_zero] at hvh1; exact zero_ne_one hvh1
  obtain ⟨gf, hvf⟩ := evalFraction_div gg gh hvh0
  refine ⟨gf, by rw [hvf, norm_div, hvh1, div_one]; exact vg, fun hlt => ?_, fun hB => ?_⟩
  · rw [norm_div, hh1', div_one] at hlt
    have hrg1 : ‖(rg : Ω)‖ < 1 := norm_lt_of_norm_sub_lt hlt hrg
    have hp : ‖π rg‖ < 1 := (hπ.1 rg).2 hrg1
    rw [hvf, norm_div, hvh1, div_one]
    have e : evalFraction π g = (evalFraction π g - π rg) + π rg := by ring
    rw [e]; exact norm_add_lt_of_norm_lt hvrg hp
  · have near : ∀ (s : Ω) (r : C.R), ‖s - r‖ < 1 → ‖evalFraction π s - π r‖ < 1 → ‖evalFraction π s - s‖ < 1 := by
      intro s r h1 h2
      have e : evalFraction π s - s = (evalFraction π s - π r) + ((π r - r) + -(s - r)) := by ring
      rw [e]; exact norm_add_lt_of_norm_lt h2 (norm_add_lt_of_norm_lt (hB r) (by rw [norm_neg]; exact h1))
    have hg' := near g rg hrg hvrg
    have hh' := near h rh hrh hvrh
    have hh0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at hh1'; exact zero_ne_one hh1'
    have e : evalFraction π (g / h) - g / h = ((evalFraction π g - g) * h + -(g * (evalFraction π h - h))) / (evalFraction π h * h) := by
      rw [hvf]; field_simp; ring
    rw [e, norm_div, norm_mul, hvh1, hh1', mul_one, div_one]
    refine norm_add_lt_of_norm_lt ?_ ?_
    · rw [norm_mul, hh1', mul_one]; exact hg'
    · rw [norm_neg, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ng) hh'

end ToricSubalgebra

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ToricSubalgebra

theorem pointsExtendToToricRefinement {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (_hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : PointsExtendToToricRefinement k Ω := by
  intro K C C' hle hT π hπ
  obtain ⟨-, hx, -, -, hR, -, -⟩ := hT
  have hST := chartRing_sup_adjoin_le_toricSubalgebra hπ C' hx (exists_complementCoord_eq_algebraMap_mul_laurentMonomial C' hx)
  have hq : ∀ f : C'.R, _ := fun f =>
    isFractionNonvanishingAt_of_mem_localizationAtCenter hπ hST (show (f : Ω) ∈ localizationAtCenter (normValuation Ω) _ from (SetLike.ext_iff.1 hR (f : Ω)).1 f.2)
  let π' : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω :=
    { toFun := fun f => evalFraction π f
      map_one' := by
        have := evalFraction_coe (π := π) 1
        simp only [OneMemClass.coe_one, map_one] at this; exact this
      map_mul' := fun f g => (evalFraction_mul (hq f).1 (hq g).1).2
      map_zero' := by
        have := evalFraction_coe (π := π) 0
        simp only [ZeroMemClass.coe_zero, map_zero] at this; exact this
      map_add' := fun f g => (evalFraction_add (hq f).1 (hq g).1).2
      commutes' := fun c => by
        have := evalFraction_coe (π := π) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R c)
        rw [AlgHom.commutes] at this; exact this }
  have hπ'f : ∀ f : C'.R, π' f = evalFraction π f := fun _ => rfl
  have hxv : ∀ i, ‖evalFraction π (C'.x i)‖ = ‖C'.x i‖ := fun i => by
    obtain ⟨γ, a, hγ, ha⟩ := hx i
    rw [ha, (evalFraction_algebraMap_mul_laurentMonomial hπ hγ a).2, norm_mul, norm_mul, norm_evalFraction_laurentMonomial hπ a]
  refine ⟨π', ⟨fun f => ⟨(hq f).2.1, (hq f).2.2.1⟩, fun i f hf => by rw [hπ'f, hf]; exact hxv i⟩,
    AlgHom.ext fun r => ?_, fun hB => ⟨fun f => ?_, fun i f hf => ?_⟩⟩
  · show evalFraction π (r : Ω) = π r
    exact evalFraction_coe r
  · have hB1 : ∀ r : C.R, ‖π r - r‖ < 1 := fun r => normValuation_lt_one_iff.1 (hB.1 r)
    exact normValuation_lt_one_iff.2 ((hq f).2.2.2 hB1)
  · obtain ⟨γ, a, hγ, ha⟩ := hx i
    have hB2 : ∀ j, ‖π (boundaryCoordInRing C j) - C.x j‖ < ‖C.x j‖ := fun j => normValuation_lt_normValuation_iff.1 (hB.2 j (boundaryCoordInRing C j) rfl)
    rw [hπ'f, hf, normValuation_lt_normValuation_iff, ha, (evalFraction_algebraMap_mul_laurentMonomial hπ hγ a).2, ← mul_sub, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left (norm_evalFraction_laurentMonomial_sub_lt hπ hB2 a) (norm_pos_iff.2 ((_root_.map_ne_zero _).2 hγ))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
