import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationPrimitiveElement
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (by simp))

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ValuationExtension

theorem exists_extension_valuation_le_one {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w) (hHBasic : HenselizationUniversalProperty k Ω w) :
    HenselizationIsImmediate k Ω w := by
  intro F s hs
  obtain ⟨c, hc, hcs⟩ := adjoin_primitive_eq_top hHBasic F s hs
  by_cases hcF : c ∈ F
  · have h1h : (1 : Ω) ∈ henselization w F := (hHBasic F).2.1 (one_mem F)
    have hr : ∀ r ∈ ((minpoly F (1 : Ω)).map (algebraMap F Ω)).roots, r ≠ 1 → w r < 1 := by
      intro r hr hr1
      rw [minpoly.one, Polynomial.map_sub, map_X, Polynomial.map_one, ← C_1, roots_X_sub_C] at hr
      exact absurd (Multiset.mem_singleton.1 hr) hr1
    obtain ⟨A, G, θ₀, hfg, hAF, hA1, hR, hG⟩ := exists_extension_of_le_one hw F 1 h1h (map_one w) hr
    refine ⟨A, G, θ₀, 1, hfg, hAF, hA1, hR, h1h, hG, fun x hx => ?_⟩
    exact (sup_le le_sup_left (adjoin_simple_le_iff.2 ((le_sup_left : F ≤ F ⊔ k⟮(1 : Ω)⟯) hcF)))
      (hcs x hx)
  · obtain ⟨Z, hZ, h1, hr, hcZ⟩ := exists_valuation_extension hHBasic F c hc hcF
    obtain ⟨A, G, θ₀, hfg, hAF, hA1, hR, hG⟩ := exists_extension_of_le_one hw F Z hZ h1 hr
    exact ⟨A, G, θ₀, Z, hfg, hAF, hA1, hR, hZ, hG, fun x hx =>
      (sup_le le_sup_left (adjoin_simple_le_iff.2 hcZ)) (hcs x hx)⟩

theorem finiteDimensional_henselization_adjoin {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w) (hHBasic : HenselizationUniversalProperty k Ω w)
    (hHenselLemma : HenselLemma k Ω w) : HenselizationOfFiniteExtension k Ω w := by
  classical
  intro F a ha
  obtain ⟨A, G, θ₀, θ, hAfg, hAF, hA1, hR, -, -, hs⟩ :=
    exists_extension_valuation_le_one hw hHBasic F {a} (by simpa using ha)
  obtain ⟨-, hcoefA, hθ₀A, hGθ, hder, hθθ₀⟩ := hR
  have ha' : a ∈ F ⊔ k⟮θ⟯ := hs a (Finset.mem_singleton_self a)
  have hle : F ⊔ k⟮θ⟯ ≤ adjoin k ((F : Set Ω) ∪ {θ}) :=
    sup_le (fun x hx => subset_adjoin k _ (Or.inl hx))
      (adjoin_simple_le_iff.2 (subset_adjoin k _ (Or.inr rfl)))
  obtain ⟨T, hTsub, haT⟩ := exists_finset_of_mem_adjoin (hle ha')
  obtain ⟨tA, htA⟩ := hAfg
  refine ⟨T.filter (· ∈ F) ∪ tA, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_union, Finset.coe_filter, Set.mem_union,
      Finset.mem_coe] at hx
    rcases hx with hx | hx
    · exact hx.2
    · exact hAF (htA ▸ Algebra.subset_adjoin hx)
  set F₀ := adjoin k (↑(T.filter (· ∈ F) ∪ tA) : Set Ω)
  obtain ⟨⟨E₀, hE₀⟩, hF₀E₀, -, -⟩ := hHBasic F₀
  have hAF₀ : ∀ x ∈ A, x ∈ F₀ := by
    intro x hx
    rw [← htA] at hx
    refine Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.adjoin_subset_integer F₀ ?_ hx
    intro y hy
    exact subset_adjoin k _ (by simp [hy])
  have hAh : ∀ x ∈ A, x ∈ henselization w F₀ := fun x hx => hF₀E₀ (hAF₀ x hx)
  have hcoef1 : ∀ i, w (G.coeff i) ≤ 1 := fun i => hA1 _ (hcoefA i)
  have hθ₀1 : w θ₀ ≤ 1 := hA1 _ hθ₀A
  have hθ1 : w θ ≤ 1 := by
    have : θ = θ₀ + (θ - θ₀) := by ring
    rw [this]; exact le_trans (Valuation.map_add _ _ _) (max_le hθ₀1 hθθ₀.le)
  have hGθ₀ : w (G.eval θ₀) < 1 := by
    have := valuation_eval_sub_le hcoef1 hθ1 hθ₀1
    rw [hGθ, zero_sub, Valuation.map_neg] at this
    exact lt_of_le_of_lt this hθθ₀
  have hD : w ((derivative G).eval θ₀) = 1 := by
    have hc' : ∀ i, w ((derivative G).coeff i) ≤ 1 := by
      intro i
      rw [coeff_derivative, map_mul]
      refine mul_le_one' (hcoef1 _) ?_
      have := valuation_natCast_le_one (w := w) (i + 1)
      simpa using this
    have h2 := lt_of_le_of_lt (valuation_eval_sub_le hc' hθ1 hθ₀1) hθθ₀
    have : (derivative G).eval θ₀ = (derivative G).eval θ - ((derivative G).eval θ -
      (derivative G).eval θ₀) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [hder]; exact h2), hder]
  obtain ⟨θ', hθ'h, hθ'0, hθ'θ₀, -⟩ := hHenselLemma.1 F₀ G θ₀
    (fun i => ⟨hAh _ (hcoefA i), hcoef1 i⟩) (hAh _ hθ₀A) hθ₀1 (by rw [hD, one_pow]; exact hGθ₀)
  rw [hD] at hθ'θ₀
  have heq : θ' = θ := by
    refine hHenselLemma.2 G θ θ' hcoef1 hθ1 hGθ hθ'0 ?_
    rw [hder]
    have : θ' - θ = (θ' - θ₀) - (θ - θ₀) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hθ'θ₀ hθθ₀)
  have hθE : θ ∈ E₀ := by rw [← SetLike.mem_coe, hE₀, ← heq]; exact hθ'h
  rw [← hE₀]
  have hTE : adjoin k (T : Set Ω) ≤ E₀ := by
    rw [adjoin_le_iff]
    intro x hx
    rcases hTsub hx with hxF | hxθ
    · rw [SetLike.mem_coe, ← SetLike.mem_coe, hE₀]
      exact hF₀E₀ (subset_adjoin k _ (Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hx, hxF⟩))))
    · rw [Set.mem_singleton_iff.1 hxθ]; exact hθE
  exact hTE haT

theorem isHenselian_henselization {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w)
    (hHBasic : HenselizationUniversalProperty k Ω w) (hHenselLemma : HenselLemma k Ω w) (hHIso : HenselizationHasIsomorphicValueGroup k Ω w)
    (hIsoUp : IsomorphismLifts k Ω w) : LocalUniformization.HenselizationIsImmediate k Ω w := by
  intro F
  refine ⟨?_, hIsoUp F, ?_, ?_⟩
  · obtain ⟨⟨E, hE⟩, -, -, hEp⟩ := hHBasic F
    exact ⟨E, hE, hHIso F E hE, (hEp E hE).1⟩
  · intro G θ₀ h1 h2 h3 h4
    obtain ⟨θ, ha, hb, hc, -⟩ := hHenselLemma.1 F G θ₀ h1 h2 h3 h4
    exact ⟨θ, ha, hb, hc⟩
  · intro s hs
    obtain ⟨A, G, θ₀, θ, -, hAF, hA1, hR, -, -, hsθ⟩ := exists_extension_valuation_le_one hw hHBasic F s hs
    exact ⟨A, G, θ₀, θ, hAF, hA1, hR, hsθ⟩

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
