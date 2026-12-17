import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.QuotientPowersMaximalIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
universe u

set_option maxHeartbeats 600000 in
theorem blowupChartGeneratesClosureIdeal_of_discretelyValued {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : BlowupChartGeneratesClosureIdeal vk := by
  intro K _ _ O ξ I J N₀ r c e₁ x hON hξ hOξ hI hLe hJ hx hN₀ hN₀e
  have hIle : I ≤ 1 := hLe.trans hJ
  obtain ⟨s, hs⟩ := exists_pow_mul_inf_le_pow_mul J 1 I hJ (fg_of_le_one 1 le_rfl) hIle
  obtain ⟨s', hs'⟩ := exists_pow_mul_inf_le_pow_mul J I N₀ hJ (fg_of_le_one I hIle) hN₀
  obtain ⟨T0, hT0⟩ := fg_of_le_one I hIle
  refine ⟨s + s' + e₁, fun e he b hb j hj hjξ B hB hBξ hAB => ?_⟩
  have hj0 : j ≠ 0 := hjξ.2.1
  have hjO : j ∈ O := mem_of_mem_one (hJ hj)
  have := isLocalRing_of_isLocalSubalgebra hB
  have hAB1 := hAB.1
  have hO1B : Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) ≤ B :=
    (Algebra.adjoin_mono (Set.subset_union_left.trans Set.subset_union_left)).trans hAB1
  have hOB : O ≤ B := fun z hz => hO1B (Algebra.subset_adjoin (Or.inl hz))
  have hjB : j ∈ B := hOB hjO
  have hIξ : ∀ f ∈ I, f ∈ nonunitsIn ξ := fun f hf => ((hI f).1 hf).2
  have hxcl : ∀ i, x i / j ^ (e + b) ∈ closureIdeal ξ B := fun i =>
    (mem_closureIdeal_iff hBξ).2 ⟨hAB1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))), div_pow_mem_nonunitsIn (hIξ _ (hx i)) hjξ _⟩
  have hIB : ∀ f ∈ I, f / j ^ b ∈ B := fun f hf => hAB1 (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hIcl : ∀ f ∈ I, f / j ^ b ∈ closureIdeal ξ B := fun f hf => (mem_closureIdeal_iff hBξ).2 ⟨hIB f hf, div_pow_mem_nonunitsIn (hIξ f hf) hjξ _⟩
  set P := Submodule.span B (Set.range (fun i => x i / j ^ (e + b)) ∪ (fun f => f / j ^ b) '' (I : Set K))
    with hP
  have hPcl : ∀ z ∈ P, z ∈ closureIdeal ξ B :=
    mem_closureIdeal_of_mem_span hξ hBξ (by rintro _ (⟨i, rfl⟩ | ⟨f, hf, rfl⟩); exacts [hxcl i, hIcl f hf])
  have hxP : ∀ i, x i / j ^ (e + b) ∈ P := fun i => subset_span (Or.inl ⟨i, rfl⟩)
  have hIP : ∀ f ∈ I, f / j ^ b ∈ P := fun f hf => subset_span (Or.inr ⟨f, hf, rfl⟩)
  have hdec := exists_sub_mem_of_mem_adjoin_union hAB1 P (by rintro _ ⟨i, rfl⟩; exact hxP i) (by rintro _ ⟨f, hf, rfl⟩; exact hIP f hf)
  have hone := div_mem_of_mem_adjoin_div_of_mem_nonunitsIn hI hJ hj hjξ hs hO1B P (j ^ (b - e)) (fun f hf => by
    rw [div_div, ← pow_add, div_pow_eq_pow_mul_div_pow hj0 (show s + (b - e) + (e - s) = b by omega)]
    exact P.smul_mem (⟨j ^ (e - s), pow_mem hjB _⟩ : B) (hIP f hf))
  have hzero : ∀ z ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)), z ∈ nonunitsIn ξ → z ∈ P := by
    intro z hz hzξ
    have := div_mem_of_mem_adjoin_div_of_mem_nonunitsIn hI hJ hj hjξ hs hO1B P 1 (fun f hf => by
      rw [div_one, div_pow_eq_pow_mul_div_pow hj0 (show s + (b - s) = b by omega)]
      exact P.smul_mem (⟨j ^ (b - s), pow_mem hjB _⟩ : B) (hIP f hf)) z hz hzξ
    rwa [div_one] at this
  have hclP : ∀ z ∈ closureIdeal ξ B, z ∈ P := by
    intro z hz
    obtain ⟨hzB, hzξ⟩ := (mem_closureIdeal_iff hBξ).1 hz
    obtain ⟨a, ha, t, ht, htu, rfl⟩ := hAB.2 z hzB
    obtain ⟨n, hn, hnP⟩ := hdec a ha
    have haξ : a ∈ nonunitsIn ξ := by
      have e : a = t * (a / t) := by field_simp [htu.2.1]
      rw [e]; exact mul_mem_nonunitsIn (hBξ htu.1) hzξ
    have hnξ : n ∈ nonunitsIn ξ := by
      have e : n = a + (-1) * (a - n) := by ring
      rw [e]; exact add_mem_nonunitsIn hξ haξ (mul_mem_nonunitsIn (neg_mem (one_mem ξ)) ((mem_closureIdeal_iff hBξ).1 (hPcl _ hnP)).2)
    have haP : a ∈ P := by
      have e : a = n + (a - n) := by ring
      rw [e]; exact add_mem (hzero n hn hnξ) hnP
    have e : a / t = (⟨t⁻¹, htu.2.2⟩ : B) • a := by change _ = t⁻¹ * a; rw [div_eq_inv_mul]
    rw [e]; exact P.smul_mem _ haP
  refine ⟨fun z hz hzξ => hPcl _ (hone z hz hzξ), fun z hz => ?_, fun y hy hyf => ?_⟩
  · obtain ⟨a, ha, t, ht, htu, rfl⟩ := hAB.2 z hz
    obtain ⟨n, hn, hnP⟩ := hdec a ha
    obtain ⟨s0, hs0, hs0P⟩ := hdec t ht
    have hU : IsUnitIn B s0 := by
      have := isUnitIn_sub_of_mem_nonunitsIn hB hBξ htu ((mem_closureIdeal_iff hBξ).1 (hPcl _ hs0P)).2 ((mem_closureIdeal_iff hBξ).1 (hPcl _ hs0P)).1
      rwa [sub_sub_cancel] at this
    refine ⟨n, hn, s0, hs0, hU, hPcl _ ?_⟩
    have hts : (t * s0)⁻¹ ∈ B := (isUnitIn_mul htu hU).2.2
    have e : a / t - n / s0 = (⟨(t * s0)⁻¹, hts⟩ : B) •
        ((⟨s0, hO1B hs0⟩ : B) • (a - n) - (⟨n, hO1B hn⟩ : B) • (t - s0)) := by
      change _ = (t * s0)⁻¹ * (s0 * (a - n) - n * (t - s0))
      field_simp [htu.2.1, hU.2.1]; ring
    rw [e]; exact P.smul_mem _ (sub_mem (P.smul_mem _ hnP) (P.smul_mem _ hs0P))
  · set Q := Submodule.span B (Set.range (fun i => x i / j ^ (e + b)) ∪ Set.range (fun l => y l / j ^ b))
      with hQ
    have hxQ : ∀ i, x i / j ^ (e + b) ∈ Q := fun i => subset_span (Or.inl ⟨i, rfl⟩)
    have hyQ : ∀ l, y l / j ^ b ∈ Q := fun l => subset_span (Or.inr ⟨l, rfl⟩)
    have hgen : P ≤ Q ⊔ SMul.smul (M := Submodule B B) (α := Submodule B K) (IsLocalRing.maximalIdeal B) P := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact Submodule.mem_sup_left (hxQ i)
      · obtain ⟨σ, α, N, hσ, hα, hσu, hw⟩ := hyf f hf
        exact div_pow_mem_sup_maximalIdeal_smul hI hJ hj hjξ hBξ hO1B hs' hN₀e (by omega) (by omega) hy hIB P Q hxQ hyQ hIP f hf σ α
          hσ hα hσu hw
    set P' := Submodule.span B (Set.range (fun i => x i / j ^ (e + b)) ∪ (fun f => f / j ^ b) '' (T0 : Set K))
      with hP'
    have hT0I : (T0 : Set K) ⊆ I := by rw [← hT0]; exact Submodule.subset_span
    have hPP' : P ≤ P' := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact subset_span (Or.inl ⟨i, rfl⟩)
      · rw [← hT0] at hf
        exact div_mem_of_mem_span hOB _ _ P' (fun x hx => subset_span (Or.inr ⟨x, hx, rfl⟩)) f hf
    have hP'P : P' ≤ P := Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hT0I))
    have hP'fg : P'.FG :=
      Submodule.fg_def.2 ⟨_, (Set.finite_range _).union (T0.finite_toSet.image _), rfl⟩
    have hsmono := Submodule.smul_mono (I := IsLocalRing.maximalIdeal B) (J := IsLocalRing.maximalIdeal B) le_rfl hPP'
    have hP'Q : P' ≤ Q := Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal B) hP'fg
      (IsLocalRing.maximalIdeal_le_jacobson _)
      ((hP'P.trans hgen).trans (sup_le_sup_left hsmono Q))
    apply Set.Subset.antisymm
    · intro z hz; exact hP'Q (hPP' (hclP z hz))
    · intro z hz
      exact mem_closureIdeal_of_mem_span hξ hBξ (by rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩); exacts [hxcl i, hIcl _ (hy l)]) z hz

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts
