import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ExtendedRing
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra
namespace ToricPointFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {C : MonomialChart (normValuation Ω) K} {π : C.R →ₐ[k] Ω}

theorem sup_adjoin_le_extendedSubalgebra (hπ : IsCentredPoint C.R C.x π) (C' : MonomialChart (normValuation Ω) K) (hx : ∀ i, ∃ a, C'.x i = laurentMonomial C.x a) :
    C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ extendedSubalgebra π hπ := by
  refine sup_le (fun r hr => isInExtendedRing_coe hπ ⟨r, hr⟩) (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨a, ha⟩ := hx i
  have h1 : ‖C'.x i‖ < 1 := normValuation_lt_one_iff.1 (C'.x_mem i).2
  show IsInExtendedRing π (C'.x i)
  rw [ha] at h1 ⊢
  have hv := norm_evalFraction_laurentMonomial hπ a
  refine ⟨(evalFraction_laurentMonomial hπ a).1, h1.le, by rw [hv]; exact h1.le, 0, by simpa using h1, ?_⟩
  simp only [map_zero, sub_zero]
  rw [hv]
  exact h1

theorem isRegularFraction_of_mem_localizationAtCenter (hπ : IsCentredPoint C.R C.x π) {S : Subalgebra k Ω} (hS : S ≤ extendedSubalgebra π hπ) {f : Ω} (hf : f ∈ localizationSetAtCenter (normValuation Ω) S) :
    IsRegularFraction π f ∧ ‖evalFraction π f‖ ≤ 1 ∧ (‖f‖ < 1 → ‖evalFraction π f‖ < 1) ∧
      ((∀ r : C.R, ‖π r - r‖ < 1) → ‖evalFraction π f - f‖ < 1) := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨gg, ng, vg, rg, hrg, hvrg⟩ := hS hg
  obtain ⟨gh, nh, vh, rh, hrh, hvrh⟩ := hS hh
  have hh1' : ‖h‖ = 1 := normValuation_eq_one_iff.1 hh1
  have hrh1 : ‖(rh : Ω)‖ = 1 := by rw [norm_eq_of_norm_sub_lt (by rw [hh1']; exact hrh), hh1']
  have hprh := norm_map_eq_one_of_norm_eq_one hπ rh hrh1
  have hvh1 : ‖evalFraction π h‖ = 1 := by
    rw [norm_eq_of_norm_sub_lt (a := π rh) (by rw [norm_sub_rev, hprh]; exact hvrh), hprh]
  have hvh0 : evalFraction π h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hvh1
    exact zero_ne_one hvh1
  obtain ⟨gf, hvf⟩ := isRegularFraction_div gg gh hvh0
  refine ⟨gf, by rw [hvf, norm_div, hvh1, div_one]; exact vg, fun hlt => ?_, fun hB => ?_⟩
  · rw [norm_div, hh1', div_one] at hlt
    have hrg1 : ‖(rg : Ω)‖ < 1 := norm_lt_of_norm_sub_lt hlt hrg
    have hp : ‖π rg‖ < 1 := (hπ.1 rg).2 hrg1
    rw [hvf, norm_div, hvh1, div_one]
    have e : evalFraction π g = (evalFraction π g - π rg) + π rg := by ring
    rw [e]
    exact norm_add_lt_of_lt hvrg hp
  · have near : ∀ (s : Ω) (r : C.R), ‖s - r‖ < 1 → ‖evalFraction π s - π r‖ < 1 → ‖evalFraction π s - s‖ < 1 := by
      intro s r h1 h2
      have e : evalFraction π s - s = (evalFraction π s - π r) + ((π r - r) + -(s - r)) := by ring
      rw [e]
      exact norm_add_lt_of_lt h2 (norm_add_lt_of_lt (hB r) (by rw [norm_neg]; exact h1))
    have hg' := near g rg hrg hvrg
    have hh' := near h rh hrh hvrh
    have hh0 : h ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hh1'
      exact zero_ne_one hh1'
    have e : evalFraction π (g / h) - g / h = ((evalFraction π g - g) * h + -(g * (evalFraction π h - h))) / (evalFraction π h * h) := by
      rw [hvf]; field_simp; ring
    rw [e, norm_div, norm_mul, hvh1, hh1', mul_one, div_one]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul, hh1', mul_one]
      exact hg'
    · rw [norm_neg, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ng) hh'

end ToricPointFractions

open Desingularization.SemistableReduction.FormalFlows.ToricPointFractions

theorem pointsExtendToToricRefinement_of_perfectBaseField {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : PointsExtendToToricRefinement k Ω := by
  intro K C C' hle hT π hπ
  obtain ⟨-, hx, -, -, hR⟩ := hT
  have hST := sup_adjoin_le_extendedSubalgebra hπ C' hx
  have hq : ∀ f : C'.R, _ := fun f =>
    isRegularFraction_of_mem_localizationAtCenter hπ hST (show (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) _ from (SetLike.ext_iff.1 hR (f : Ω)).1 f.2)
  let π' : C'.R →ₐ[k] Ω :=
    { toFun := fun f => evalFraction π f
      map_one' := by
        have := evalFraction_coe (π := π) 1
        simp only [OneMemClass.coe_one, map_one] at this
        exact this
      map_mul' := fun f g => (isRegularFraction_mul (hq f).1 (hq g).1).2
      map_zero' := by
        have := evalFraction_coe (π := π) 0
        simp only [ZeroMemClass.coe_zero, map_zero] at this
        exact this
      map_add' := fun f g => (isRegularFraction_add (hq f).1 (hq g).1).2
      commutes' := fun c => by
        have := evalFraction_coe (π := π) (algebraMap k C.R c)
        rw [AlgHom.commutes] at this
        exact this }
  have hπ'f : ∀ f : C'.R, π' f = evalFraction π f := fun _ => rfl
  have hxv : ∀ i, ‖evalFraction π (C'.x i)‖ = ‖C'.x i‖ := fun i => by
    obtain ⟨a, ha⟩ := hx i
    rw [ha]
    exact norm_evalFraction_laurentMonomial hπ a
  refine ⟨π', ⟨fun f => ⟨(hq f).2.1, (hq f).2.2.1⟩, fun i f hf => by rw [hπ'f, hf]; exact hxv i⟩,
    AlgHom.ext fun r => ?_, fun hB => ⟨fun f => ?_, fun i f hf => ?_⟩⟩
  · show evalFraction π (r : Ω) = π r
    exact evalFraction_coe r
  · have hB1 : ∀ r : C.R, ‖π r - r‖ < 1 := fun r => normValuation_lt_one_iff.1 (hB.1 r)
    exact normValuation_lt_one_iff.2 ((hq f).2.2.2 hB1)
  · obtain ⟨a, ha⟩ := hx i
    have hB2 : ∀ j, ‖π (coordinate C j) - C.x j‖ < ‖C.x j‖ := fun j => normValuation_lt_iff.1 (hB.2 j (coordinate C j) rfl)
    rw [hπ'f, hf, normValuation_lt_iff, ha]
    exact norm_evalFraction_laurentMonomial_sub_lt hπ hB2 a

end Desingularization.SemistableReduction.FormalFlows
