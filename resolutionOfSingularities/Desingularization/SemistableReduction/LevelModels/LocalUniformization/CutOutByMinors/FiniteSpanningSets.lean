import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoordinateCutOut
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_span_of_le {R₀ R : Subalgebra vk.integer K} (h : R₀ ≤ R) (S : Set K) : span R (span R₀ S) = span R S := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have e : a • x = (⟨a, h a.2⟩ : R) • x := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem exists_finite_span_eq_span_closureIdeal (hI : IdealSheafProperties vk) {W : ModelSpace vk K} {ξ O : Subalgebra vk.integer K} (hCl : IsCoherentIdealSheaf W (closureIdeal ξ)) (hO : GlobalPrincipalization.IsAffineChart O) (hOW : spec O ⊆ W)
    (hle : ∀ R ∈ spec O, O ≤ R) (hξO : ξ ∈ spec O) : ∃ T' : Set K, T'.Finite ∧ span O T' = span O (closureIdeal ξ O) := by
  obtain ⟨S, hSf, hSO, -, hS⟩ := hCl O hO hOW
  refine ⟨S, hSf, ?_⟩
  have hsec := (hI.sec_gen (A := O) (J := closureIdeal ξ) (S := S) ⟨hSO, hS⟩).1
  have hcl : closureIdeal ξ O = sections O (closureIdeal ξ) := by
    ext f
    constructor
    · intro hf
      exact ⟨hf.1, fun R hR => ⟨hle R hR hf.1, fun hRξ => hf.2 ((hle R hR).trans hRξ)⟩⟩
    · intro hf
      exact ⟨hf.1, fun _ => (hf.2 ξ hξO).2 le_rfl⟩
  rw [hcl, hsec, span_span_of_le le_rfl]

theorem exists_finite_span_eq_mulInvSpan {N : Subalgebra vk.integer K'} (hcoh : ∀ I J : Ideal N, I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG)
    (hfrac : ∀ x : K', ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ x = a / b) {Δ D : Set K'} (hDf : D.Finite) (hDsub : D ⊆ Δ) (hD : Δ ⊆ span N D) :
    ∃ S : Set K', S.Finite ∧ span N S = mulInvSpan N Δ := by
  classical
  by_cases h0 : ∀ δ ∈ D, δ = 0
  · refine ⟨∅, Set.finite_empty, ?_⟩
    have hΔ0 : ∀ δ ∈ Δ, δ = 0 := by
      intro δ hδ
      have h1 : δ ∈ Submodule.span N D := hD hδ
      have hle : Submodule.span N D ≤ ⊥ := Submodule.span_le.2 (fun x hx => by simp [h0 x hx])
      simpa using hle h1
    apply Set.Subset.antisymm
    · intro x hx
      have h1 : x ∈ Submodule.span N (∅ : Set K') := hx
      rw [Submodule.span_empty, Submodule.mem_bot] at h1
      rw [h1]
      exact Submodule.zero_mem _
    · refine fun x hx => (Submodule.span_le.2 ?_ : Submodule.span N _ ≤ Submodule.span N (∅ : Set K')) hx
      rintro x ⟨δ, hδ, z, -, rfl⟩
      rw [hΔ0 δ hδ, mul_zero]
      exact Submodule.zero_mem _
  push Not at h0
  obtain ⟨δ₀, hδ₀D, hδ₀⟩ := h0
  obtain ⟨b, hbN, hb0, hbD⟩ : ∃ b ∈ N, b ≠ 0 ∧ ∀ δ ∈ D, b * δ ∈ N := by
    choose n hn d hd hd0 he using hfrac
    refine ⟨∏ δ ∈ hDf.toFinset, d δ, Subalgebra.prod_mem _ fun δ _ => hd δ,
      Finset.prod_ne_zero_iff.2 fun δ _ => hd0 δ, fun δ hδ => ?_⟩
    rw [← Finset.mul_prod_erase _ _ (hDf.mem_toFinset.2 hδ)]
    have hδe : d δ * δ = n δ := by
      have h9 : d δ * (n δ / d δ) = n δ := by
        have := hd0 δ
        field_simp
      rwa [← he δ] at h9
    have h1 : d δ * (∏ x ∈ hDf.toFinset.erase δ, d x) * δ = (∏ x ∈ hDf.toFinset.erase δ, d x) * n δ := by
      rw [← hδe]
      ring
    rw [h1]
    exact N.mul_mem (Subalgebra.prod_mem _ fun x _ => hd x) (hn δ)
  have ha₀N : b * δ₀ ∈ N := hbD δ₀ hδ₀D
  have ha₀0 : b * δ₀ ≠ 0 := mul_ne_zero hb0 hδ₀
  haveI := hDf.to_subtype
  let gen : D → N := fun δ => ⟨b * δ, hbD δ δ.2⟩
  have hIfg : (Ideal.span (Set.range gen)).FG := Submodule.fg_span (Set.finite_range gen)
  have hPfg : (Ideal.span {(⟨b * δ₀ * b, N.mul_mem ha₀N hbN⟩ : N)}).FG :=
    Submodule.fg_span (Set.finite_singleton _)
  obtain ⟨s, hs⟩ := (hcoh _ _ hPfg hIfg).2
  have hcolz : ∀ w : N, w ∈ (Ideal.span {(⟨b * δ₀ * b, N.mul_mem ha₀N hbN⟩ : N)}).colon (Ideal.span (Set.range gen) : Set N) →
      ∀ δ ∈ D, (w : K') / (b * δ₀) * δ ∈ N := by
    intro w hw δ hδ
    have h1 := Submodule.mem_colon.1 hw _ (Ideal.subset_span ⟨⟨δ, hδ⟩, rfl⟩)
    obtain ⟨n, hn⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 : (n : K') * (b * δ₀ * b) = (w : K') * (b * δ) := congrArg Subtype.val hn
    have h4 : (w : K') * δ = n * (b * δ₀) :=
      mul_right_cancel₀ hb0 (by linear_combination (-1 : K') * h2)
    rw [div_mul_eq_mul_div, h4, mul_div_cancel_right₀ _ ha₀0]
    exact n.2
  have hzΔ : ∀ z : K', (∀ δ ∈ D, z * δ ∈ N) → ∀ δ ∈ Δ, z * δ ∈ N := by
    intro z hz δ hδ
    have h1 : δ ∈ Submodule.span N D := hD hδ
    clear hδ
    induction h1 using Submodule.span_induction with
    | mem x hx => exact hz x hx
    | zero => rw [mul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact N.add_mem hx hy
    | smul r x _ hx =>
      have e : z * (r • x) = (r : K') * (z * x) := by
        rw [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [e]
      exact N.mul_mem r.2 hx
  refine ⟨Set.image2 (fun (w : N) (δ : K') => (w : K') / (b * δ₀) * δ) (s : Set N) D,
    Set.Finite.image2 _ s.finite_toSet hDf, ?_⟩
  set T := Submodule.span N (Set.image2 (fun (w : N) (δ : K') => (w : K') / (b * δ₀) * δ) (s : Set N) D) with hT
  apply Set.Subset.antisymm
  · refine fun x hx => (Submodule.span_le.2 ?_ : T ≤ Submodule.span N _) hx
    rintro _ ⟨w, hw, δ, hδ, rfl⟩
    have hwc : w ∈ (Ideal.span {(⟨b * δ₀ * b, N.mul_mem ha₀N hbN⟩ : N)}).colon (Ideal.span (Set.range gen) : Set N) := by
      rw [← hs]
      exact Submodule.subset_span hw
    exact Submodule.subset_span ⟨δ, hDsub hδ, (w : K') / (b * δ₀), hzΔ _ (hcolz w hwc), rfl⟩
  · refine fun x hx => (Submodule.span_le.2 ?_ : Submodule.span N _ ≤ T) hx
    rintro x ⟨δ, hδ, z, hz, rfl⟩
    have hwN : z * (b * δ₀) ∈ N := by
      have e : z * (b * δ₀) = b * (z * δ₀) := by ring
      rw [e]
      exact N.mul_mem hbN (hz δ₀ (hDsub hδ₀D))
    have hwc : (⟨z * (b * δ₀), hwN⟩ : N) ∈ (Ideal.span {(⟨b * δ₀ * b, N.mul_mem ha₀N hbN⟩ : N)}).colon
        (Ideal.span (Set.range gen) : Set N) := by
      refine Submodule.mem_colon.2 fun q hq => ?_
      have hq' : q ∈ Ideal.span (Set.range gen) := hq
      clear hq
      induction hq' using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨δ', rfl⟩ := hq
        exact Ideal.mem_span_singleton'.2 ⟨⟨z * δ', hz δ' (hDsub δ'.2)⟩, Subtype.ext (by
          show z * (δ' : K') * (b * δ₀ * b) = z * (b * δ₀) * (b * δ'); ring)⟩
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add q r _ _ hq hr => rw [smul_add]; exact Submodule.add_mem _ hq hr
      | smul a q _ hq => rw [smul_comm]; exact Submodule.smul_mem _ _ hq
    rw [← hs] at hwc
    have c1 : ∀ w : N, w ∈ Submodule.span N (s : Set N) → ∀ δ' ∈ D, (w : K') / (b * δ₀) * δ' ∈ T := by
      intro w hw δ' hδ'
      induction hw using Submodule.span_induction with
      | mem w hw => exact Submodule.subset_span ⟨w, hw, δ', hδ', rfl⟩
      | zero => simp
      | add u v _ _ hu hv =>
        have e : ((u + v : N) : K') / (b * δ₀) * δ' = (u : K') / (b * δ₀) * δ' + (v : K') / (b * δ₀) * δ' := by
          push_cast; ring
        rw [e]
        exact T.add_mem hu hv
      | smul r u _ hu =>
        have e : ((r • u : N) : K') / (b * δ₀) * δ' = r • ((u : K') / (b * δ₀) * δ') := by
          change (r : K') * (u : K') / (b * δ₀) * δ' = (r : K') * ((u : K') / (b * δ₀) * δ'); ring
        rw [e]
        exact T.smul_mem r hu
    have h1 : δ ∈ Submodule.span N D := hD hδ
    have c2 : z * (b * δ₀) / (b * δ₀) * δ ∈ T := by
      clear hδ
      induction h1 using Submodule.span_induction with
      | mem x hx => exact c1 _ hwc x hx
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact T.add_mem hx hy
      | smul r x _ hx =>
        have e : z * (b * δ₀) / (b * δ₀) * (r • x) = r • (z * (b * δ₀) / (b * δ₀) * x) := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; ring
        rw [e]
        exact T.smul_mem r hx
    rwa [mul_div_cancel_right₀ _ ha₀0] at c2
end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorIdealIsStable
