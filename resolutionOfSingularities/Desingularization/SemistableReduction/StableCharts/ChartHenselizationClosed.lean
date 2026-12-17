import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.HenselianRootAdjoin
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace PrimitiveHenselianRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω]

theorem isHenselianRoot_X {A : Subalgebra k Ω} : IsHenselianRoot w A X 0 0 := by
  refine ⟨monic_X, fun i => ?_, zero_mem _, by simp, by simp, by simp⟩
  rw [coeff_X]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem chartHenselizationClosed_of_primitiveHenselRootExists (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hN : ChartsIntegrallyClosed k Ω w)
    (hU : ExistsChartOfAdjoinHenselRoot k Ω w) (hP : PrimitiveHenselRootExists k Ω w) : ChartHenselizationClosed k Ω w := by
  classical
  intro K C
  have hRle : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have hpair : ∀ a ∈ localHenselization w C.R, ∀ b ∈ localHenselization w C.R, ∃ G θ₀ θ, IsHenselianRoot w C.R G θ₀ θ ∧
      a ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}) ∧ b ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ}) := by
    intro a ha b hb
    obtain ⟨G, θ₀, θ, hH, heq, -, hloc⟩ := hP K C {a, b} (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [ha, hb])
    have hmem : ∀ x ∈ ({a, b} : Finset Ω), x ∈ (K ⊔ k⟮θ⟯ : IntermediateField k Ω) :=
      fun x hx => by
        rw [← heq]
        exact le_sup_right (a := K) (subset_adjoin k _ (Finset.mem_coe.2 hx))
    exact ⟨G, θ₀, θ, hH, hloc a (hmem a (by simp)) ha, hloc b (hmem b (by simp)) hb⟩
  have hRl : ∀ x ∈ C.R, x ∈ localHenselization w C.R := fun x hx =>
    centerSubalgebra_sup_adjoin_subset_localHenselization (isHenselianRoot_X (A := C.R)) (le_localizationAtCenterSubalgebra _ (le_sup_left (a := C.R) hx))
  let S : Subalgebra k Ω :=
    { carrier := localHenselization w C.R
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨G, θ₀, θ, hH, h1, h2⟩ := hpair a ha b hb
        exact centerSubalgebra_sup_adjoin_subset_localHenselization hH (mul_mem h1 h2)
      add_mem' := fun {a b} ha hb => by
        obtain ⟨G, θ₀, θ, hH, h1, h2⟩ := hpair a ha b hb
        exact centerSubalgebra_sup_adjoin_subset_localHenselization hH (add_mem h1 h2)
      algebraMap_mem' := fun c => hRl _ (C.R.algebraMap_mem c) }
  have hS1 : ∀ f ∈ S, w f ≤ 1 := by
    intro f hf
    obtain ⟨G, θ₀, θ, hH, hf⟩ := exists_isHenselianRoot_of_mem_localHenselization C hf
    exact valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin hw hRle fun z hz => by
      rw [Set.mem_singleton_iff.1 hz]
      exact hH.valuation_le_one hRle) f hf
  have hSinv : ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S := by
    intro f hf h1
    obtain ⟨G, θ₀, θ, hH, hf⟩ := exists_isHenselianRoot_of_mem_localHenselization C hf
    exact centerSubalgebra_sup_adjoin_subset_localHenselization hH (inv_mem_localizationAtCenterSubalgebra hf h1)
  have hSctr : ∀ B : Subalgebra k Ω, B ≤ S → localizationAtCenterSubalgebra w B ≤ S := by
    intro B hB
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hB hg) (hSinv _ (hB hh) h1)
  refine ⟨⟨S, rfl, fun x hx => hRl x hx, hS1, hSinv⟩, ?_⟩
  intro B hB g hg
  obtain ⟨G, θ₀, θ, hm, hc, h0, h1, h2, h3, hgθ⟩ := hg
  have hBS : B ≤ S := fun x hx => hB hx
  have hcS : ∀ x ∈ localizationSetAtCenter w B, x ∈ S := fun x hx => hSctr B hBS hx
  set s : Finset Ω := insert θ₀ (G.support.image G.coeff) with hs
  have hsS : (↑s : Set Ω) ⊆ localHenselization w C.R := by
    intro x hx
    rw [hs, Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact hcS _ h0
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hcS _ (hc i)
  obtain ⟨G₁, θ₀₁, θ₁, hH₁, heq, -, hloc⟩ := hP K C s hsS
  have hsR₁ : ∀ x ∈ s, x ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ₁}) := fun x hx => by
    have hxK : x ∈ (K ⊔ k⟮θ₁⟯ : IntermediateField k Ω) := by
      rw [← heq]
      exact le_sup_right (a := K) (subset_adjoin k _ (Finset.mem_coe.2 hx))
    exact hloc x hxK (hsS hx)
  have hHR₁ : IsHenselianRoot w (localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k {θ₁})) G θ₀ θ := by
    refine ⟨hm, fun i => ?_, hsR₁ _ (Finset.mem_insert_self _ _), h1, h2, h3⟩
    by_cases hi : i ∈ G.support
    · exact hsR₁ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
    · rw [notMem_support_iff.1 hi]
      exact zero_mem _
  have hθS : θ ∈ S := mem_localHenselization_of_isHenselianRoot_adjoin hw hN hU C hH₁ hHR₁
  have hle : B ⊔ Algebra.adjoin k {θ} ≤ S :=
    sup_le hBS (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθS))
  exact hSctr _ hle hgθ

end PrimitiveHenselianRoot
open Desingularization.SemistableReduction.FormalFlows.PrimitiveHenselianRoot

theorem chartHenselizationClosed_of_chartsIntegrallyClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hN : ChartsIntegrallyClosed k Ω w) : ChartHenselizationClosed k Ω w :=
  chartHenselizationClosed_of_primitiveHenselRootExists hw hN (existsChartOfAdjoinHenselRoot_of_chartsIntegrallyClosed hw (chartExtendsSameResidueField_of_isAlgClosed hw) hN) (primitiveHenselRootExists_of_chartsIntegrallyClosed hw hN)

end Desingularization.SemistableReduction.FormalFlows
