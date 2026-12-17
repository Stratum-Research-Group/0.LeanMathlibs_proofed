import Desingularization.SemistableReduction.StableCharts.ChartInclusions
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
namespace LetterActions
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

section
variable {L L' : Type u} [Field L] [Field L'] {F : Type u} [NormedField F]

noncomputable def scaledRenameHom {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e)
    (r : R') : MvPolynomial (Fin e') R →+* MvPolynomial (Fin e) R' :=
  eval₂Hom (C.comp ι) fun i => C r * X (idx i)

theorem evalPoint_comp_scaledRenameHom {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e)
    (r : R') (π : R' →+* F) (t : Fin e → F) :
    (Desingularization.HenselianFunctions.evalPoint π t).comp (scaledRenameHom ι idx r) = Desingularization.HenselianFunctions.evalPoint (π.comp ι) fun i => π r * t (idx i) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [scaledRenameHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp [scaledRenameHom, Desingularization.HenselianFunctions.evalPoint]

theorem scaledRenameHom_mem_maximalIdealMvPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e) (r : R')
    (v : Valuation L ℝ≥0) (v' : Valuation L' ℝ≥0) (hι : ∀ x : R, v (x : L) < 1 → v' (ι x : L') < 1) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e', scaledRenameHom ι idx r x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e := by
  intro x hx
  have key : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e' ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e).comap (scaledRenameHom ι idx r) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    show scaledRenameHom ι idx r (C y) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e
    simp only [scaledRenameHom, eval₂Hom_C, RingHom.comp_apply]
    exact Ideal.subset_span ⟨ι y, hι y hy, rfl⟩
  exact key hx

end

section
variable {R : Type u} [CommRing R] [Nontrivial R] {F : Type u} [NormedField F]

theorem exists_common_factor_of_ratio_mem (π : R →+* F) {e : ℕ} (ν ν₀ : R) (s : Fin e → F)
    (hb : ∀ l, ‖π ν * s l‖ ≤ 1) (hb₀ : ∀ l, ‖π ν₀ * s l‖ ≤ 1)
    (hs₀ : ν₀ ≠ 0 → ‖π ν‖ ≤ ‖π ν₀‖ → ∃ r, r * ν₀ = ν) (hs : ν ≠ 0 → ‖π ν₀‖ ≤ ‖π ν‖ → ∃ r, r * ν = ν₀) :
    ∃ μ r₀ r₁ : R, μ ≠ 0 ∧ r₀ * μ = ν₀ ∧ r₁ * μ = ν ∧ ∃ t : Fin e → F, (∀ l, ‖t l‖ ≤ 1) ∧
      (∀ l, π r₀ * t l = π ν₀ * s l) ∧ ∀ l, π r₁ * t l = π ν * s l := by
  by_cases h0 : ν₀ = 0
  · by_cases h1 : ν = 0
    · refine ⟨1, 0, 0, one_ne_zero, by simp [h0], by simp [h1], 0, fun l => by simp,
        fun l => by simp [h0], fun l => by simp [h1]⟩
    · obtain ⟨r, hr⟩ := hs h1 (by simp [h0])
      refine ⟨ν, r, 1, h1, hr, one_mul _, fun l => π ν * s l, hb, fun l => ?_, fun l => by simp⟩
      rw [← hr, map_mul, mul_assoc]
  · by_cases hle : ‖π ν‖ ≤ ‖π ν₀‖
    · obtain ⟨r, hr⟩ := hs₀ h0 hle
      refine ⟨ν₀, 1, r, h0, one_mul _, hr, fun l => π ν₀ * s l, hb₀, fun l => by simp, fun l => ?_⟩
      rw [← hr, map_mul, mul_assoc]
    · have h1 : ν ≠ 0 := by
        rintro rfl
        simp at hle
      obtain ⟨r, hr⟩ := hs h1 (le_of_lt (not_le.1 hle))
      refine ⟨ν, r, 1, h1, hr, one_mul _, fun l => π ν * s l, hb, fun l => ?_, fun l => by simp⟩
      rw [← hr, map_mul, mul_assoc]

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem coe_mem_productChartRing (C : MonomialChart (normValuation Ω) K) (x : chartSubring C) : ((x : K) : Ω) ∈ productChartRing C a :=
  localRing_le_productChartRing C (show ((x : K) : Ω) ∈ C.R from x.2)

def chartLocalRingHom (S : ProductChartAtlas K a) (C : MonomialChart (normValuation Ω) K) : chartSubring C →+* S.𝒜.R (S.eA.symm C) where
  toFun x := ⟨⟨((x : K) : Ω), mem_adjoinTuple_of_mem_productChartRing C _ (coe_mem_productChartRing C x)⟩, ((S.sameElements_chartRing_productChartRing C).mem _).2 (coe_mem_productChartRing C x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem chartLocalRingHom_coe (S : ProductChartAtlas K a) (C : MonomialChart (normValuation Ω) K) (x : chartSubring C) :
    (((chartLocalRingHom S C x : S.𝒜.R (S.eA.symm C)) : adjoinTuple K a) : Ω) = ((x : K) : Ω) := rfl

end LetterActions
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
