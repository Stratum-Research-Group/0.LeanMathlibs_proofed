import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DerivativeValuation
noncomputable section
open scoped NNReal
open Polynomial IntermediateField
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem adjoin_le_valuationSubalgebra {S : Set Ω} (hS : ∀ a ∈ S, w a ≤ 1) :
    Algebra.adjoin (groundValuationRing k w) S ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := Algebra.adjoin_le hS

theorem centerSubalgebra_adjoin_le_valuationSubalgebra {S : Set Ω} (hS : ∀ a ∈ S, w a ≤ 1) :
    localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S) ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) :=
  valuation_le_one_of_mem_centerSubalgebra fun f hf => adjoin_le_valuationSubalgebra hS hf

theorem memIdealSpanSupMaximalIdealOfBase_adjoin_of_lt_one {ι : Type} [Fintype ι] (u₀ : ι → Ω) (hu₀ : ∀ i, w (u₀ i) < 1) :
    ∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range u₀)), w f < 1 →
      MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range u₀))) u₀ f := by
  have e : Algebra.adjoin (groundValuationRing k w) (Set.range u₀) =
      (⊥ : Subalgebra (groundValuationRing k w) Ω) ⊔ Algebra.adjoin (groundValuationRing k w) (insert 0 (Set.range u₀)) := by
    rw [Algebra.adjoin_insert_zero, bot_sup_eq]
  have hmem : ∀ i, u₀ i ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range u₀)) := fun i =>
    le_centerSubalgebra _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine memIdealSpanSupMaximalIdealOfBase_of_valuation_lt_one (R := ⊥) (z := 0) (s := Set.range u₀) (congrArg (localizationAtCenterSubalgebra w) e) ?_ (fun i => ⟨hmem i, hu₀ i⟩) ?_ ?_
  · rw [← e]; exact fun f hf => adjoin_le_valuationSubalgebra (by rintro _ ⟨i, rfl⟩; exact (hu₀ i).le) hf
  · rintro _ ⟨i, rfl⟩; exact MemIdealSpanSupMaximalIdealOfBase.generator i
  · intro H hH h1
    rw [← coeff_zero_eq_eval_zero] at h1 ⊢
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hH 0)
    rw [← hc] at h1 ⊢
    exact MemIdealSpanSupMaximalIdealOfBase.algebraMap_of_valuation_lt_one (ϖ := (c : k)) h1

section
variable {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ) (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1)

include hρ in
theorem subalgebraResidueField_centerSubalgebra_adjoin {S : Set Ω} (hS : ∀ a ∈ S, w a ≤ 1) :
    subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S)) =
      IntermediateField.adjoin (baseResidueField ρ hρ) (ρ '' {f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ S}) := by
  have hval : Subtype.val '' {f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ S} = S := by
    ext f; constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hf; exact ⟨⟨f, hS f hf⟩, hf, rfl⟩
  ext a
  rw [mem_intermediateField_adjoin_residue_iff ρ hρ, hval, mem_subalgebraResidueField_iff ρ hρ (centerSubalgebra_adjoin_le_valuationSubalgebra hS) (centerSubalgebra_centerSubalgebra _)]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, centerSubalgebra_adjoin_le_valuationSubalgebra hS hf⟩, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩

include hρ in
theorem trdeg_residueField_adjoin_eq_zero_of_lt_one {S : Set Ω} (hS : ∀ a ∈ S, w a < 1) :
    Algebra.trdeg (baseResidueField ρ hρ) (subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S))) = 0 := by
  have hb : subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S)) = ⊥ := by
    rw [subalgebraResidueField_centerSubalgebra_adjoin ρ hρ fun a ha => (hS a ha).le, eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨f, hf, rfl⟩
    rw [(hρ f).2 (hS _ hf)]; exact zero_mem _
  rw [hb]
  exact _root_.trdeg_eq_zero

omit [Algebra (groundValuationRing k w) κ] in
theorem centerSubalgebra_adjoin_insert (S : Set Ω) (t : Ω) :
    localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert t S)) = localizationAtCenterSubalgebra w (adjoinElement (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S)) t) := by
  rw [adjoinElement, centerSubalgebra_sup_centerSubalgebra, insert_empty_eq, ← Algebra.adjoin_union, Set.union_singleton]

include hρ in
theorem exists_memIdealSpanSupMaximalIdealOfBase_adjoin_finset {ι : Type} [Fintype ι] (u₀ : ι → Ω) (hu₀ : ∀ i, w (u₀ i) < 1) (T : Finset Ω) :
    (∀ t ∈ T, w t ≤ 1) → ∃ (n m : ℕ) (v : Fin n → Ω), n + m = T.card ∧
      (∀ j, v j ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀)) ∧ w (v j) < 1) ∧
      (∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀)), w f < 1 →
        MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀))) (Sum.elim u₀ v) f) ∧
      Algebra.trdeg (baseResidueField ρ hρ) (subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀)))) = m := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, 0, Fin.elim0, rfl, fun j => j.elim0, ?_, ?_⟩
    · rw [Finset.coe_empty, Set.empty_union]
      intro f hf h1
      exact MemIdealSpanSupMaximalIdealOfBase.trans le_rfl (fun i => MemIdealSpanSupMaximalIdealOfBase.generator (z := Sum.elim u₀ Fin.elim0) (Sum.inl i)) (memIdealSpanSupMaximalIdealOfBase_adjoin_of_lt_one u₀ hu₀ f hf h1)
    · rw [Finset.coe_empty, Set.empty_union, Nat.cast_zero]
      exact trdeg_residueField_adjoin_eq_zero_of_lt_one ρ hρ (by rintro _ ⟨i, rfl⟩; exact hu₀ i)
  | insert t T htT ih =>
    intro hT
    obtain ⟨n, m, v, hnm, hv, hgen, htd⟩ := ih fun a ha => hT a (Finset.mem_insert_of_mem ha)
    have ht : w t ≤ 1 := hT t (Finset.mem_insert_self t T)
    have hS : ∀ a ∈ (↑T ∪ Set.range u₀ : Set Ω), w a ≤ 1 := by
      rintro a (ha | ⟨i, rfl⟩)
      · exact hT a (Finset.mem_insert_of_mem ha)
      · exact (hu₀ i).le
    have hR' : localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑(insert t T) ∪ Set.range u₀)) =
        localizationAtCenterSubalgebra w (adjoinElement (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀))) t) := by
      rw [Finset.coe_insert, Set.insert_union, centerSubalgebra_adjoin_insert]
    have hu0R : ∀ i, u₀ i ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀)) := fun i =>
      le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    rw [hR', Finset.card_insert_of_notMem htT]
    generalize hRdef : localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (↑T ∪ Set.range u₀)) = R at *
    have hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := hRdef ▸ centerSubalgebra_adjoin_le_valuationSubalgebra hS
    have hRc : localizationAtCenterSubalgebra w R = R := hRdef ▸ centerSubalgebra_centerSubalgebra _
    have hu : ∀ i, Sum.elim u₀ v i ∈ R ∧ w (Sum.elim u₀ v i) < 1 := by
      rintro (i | j)
      · exact ⟨hu0R i, hu₀ i⟩
      · exact hv j
    by_cases halg : IsAlgebraic (subalgebraResidueField ρ hρ R) (ρ ⟨t, ht⟩)
    · obtain ⟨h, hm⟩ := exists_isResidueMinpolyLift ρ hρ hRv hRc ht halg
      have hhR' : h.eval t ∈ localizationAtCenterSubalgebra w (adjoinElement R t) := eval_mem_of_le (le_centerSubalgebra_adjoinElement R t) (mem_centerSubalgebra_adjoinElement R t) hm.2.1
      have hv' : ∀ j, Fin.snoc (α := fun _ => Ω) v (h.eval t) j ∈ localizationAtCenterSubalgebra w (adjoinElement R t) ∧
          w (Fin.snoc (α := fun _ => Ω) v (h.eval t) j) < 1 := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]; exact ⟨hhR', hm.2.2.1⟩
        · rw [Fin.snoc_castSucc]; exact ⟨le_centerSubalgebra_adjoinElement R t (hv i).1, (hv i).2⟩
      refine ⟨n + 1, m, Fin.snoc (α := fun _ => Ω) v (h.eval t), by omega, hv', ?_, ?_⟩
      · refine memIdealSpanSupMaximalIdealOfBase_of_isResidueMinpolyLift hRv hgen ht hm ?_ ?_ ?_
        · rintro (i | j)
          · exact ⟨le_centerSubalgebra_adjoinElement R t (hu0R i), hu₀ i⟩
          · exact hv' j
        · rintro (i | j)
          · exact MemIdealSpanSupMaximalIdealOfBase.generator (z := Sum.elim u₀ (Fin.snoc (α := fun _ => Ω) v (h.eval t))) (Sum.inl i)
          · have := MemIdealSpanSupMaximalIdealOfBase.generator (R := localizationAtCenterSubalgebra w (adjoinElement R t)) (z := Sum.elim u₀ (Fin.snoc (α := fun _ => Ω) v (h.eval t)))
              (Sum.inr (Fin.castSucc j))
            rwa [Sum.elim_inr, Fin.snoc_castSucc] at this
        · have := MemIdealSpanSupMaximalIdealOfBase.generator (R := localizationAtCenterSubalgebra w (adjoinElement R t)) (z := Sum.elim u₀ (Fin.snoc (α := fun _ => Ω) v (h.eval t)))
            (Sum.inr (Fin.last n))
          rwa [Sum.elim_inr, Fin.snoc_last] at this
      · rw [subalgebraResidueField_centerSubalgebra_adjoinElement ρ hρ hRv ht, trdeg_sup_adjoin_of_isAlgebraic halg, htd]
    · refine ⟨n, m + 1, v, by omega, fun j => ⟨le_centerSubalgebra_adjoinElement R t (hv j).1, (hv j).2⟩,
        memIdealSpanSupMaximalIdealOfBase_of_transcendental ρ hρ hRv hu hgen ht halg, ?_⟩
      rw [subalgebraResidueField_centerSubalgebra_adjoinElement ρ hρ hRv ht, trdeg_sup_adjoin_of_transcendental halg, htd, Nat.cast_succ]

include hρ in
theorem memIdealSpanSupMaximalIdealOfBase_and_trdeg_eq_of_root {R : Subalgebra (groundValuationRing k w) Ω} (hRv : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) (hRc : localizationAtCenterSubalgebra w R = R)
    {ι : Type} [Fintype ι] {u : ι → Ω} (hu : ∀ i, u i ∈ R ∧ w (u i) < 1) (hgen : ∀ f ∈ R, w f < 1 → MemIdealSpanSupMaximalIdealOfBase R u f)
    {θ : Ω} (hθ : w θ ≤ 1) {G : Polynomial Ω} (hGm : G.Monic) (hGc : ∀ i, G.coeff i ∈ R) (h0 : G.eval θ = 0)
    (h1 : w ((derivative G).eval θ) = 1) :
    (∀ f ∈ localizationAtCenterSubalgebra w (adjoinElement R θ), w f < 1 → MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (adjoinElement R θ)) u f) ∧
      Algebra.trdeg (baseResidueField ρ hρ) (subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (adjoinElement R θ))) = Algebra.trdeg (baseResidueField ρ hρ) (subalgebraResidueField ρ hρ R) := by
  have hF : ∀ f (hf : f ∈ R), ρ ⟨f, hRv hf⟩ ∈ Set.range (algebraMap (subalgebraResidueField ρ hρ R) κ) :=
    fun f hf => ⟨⟨_, residue_mem_subalgebraResidueField ρ hρ hRv hf⟩, rfl⟩
  have halg : IsAlgebraic (subalgebraResidueField ρ hρ R) (ρ ⟨θ, hθ⟩) := by
    obtain ⟨q, hq, -, hq0⟩ := exists_aeval_residue_eq_zero_of_valuation_eval_lt_one ρ hρ hRv hF hθ hGc (by rw [h0, map_zero]; exact zero_lt_one)
    refine ⟨q, fun hz => ?_, hq⟩
    have := hq0 hz G.natDegree
    rw [← Polynomial.leadingCoeff, hGm.leadingCoeff, map_one] at this
    exact lt_irrefl _ this
  obtain ⟨h, hm⟩ := exists_isResidueMinpolyLift ρ hρ hRv hRc hθ halg
  have hinv : ∀ f ∈ localizationAtCenterSubalgebra w (adjoinElement R θ), w f = 1 → f⁻¹ ∈ localizationAtCenterSubalgebra w (adjoinElement R θ) := fun f hf hf1 => by
    rw [← centerSubalgebra_centerSubalgebra]; exact ⟨1, one_mem _, f, hf, hf1, by simp⟩
  have hh := memIdealSpanSupMaximalIdealOfBase_eval_of_derivative_eq_one (u := u) (le_centerSubalgebra_adjoinElement R θ) (mem_centerSubalgebra_adjoinElement R θ) hθ (fun f hf => hRv hf) hinv
    (fun H hH h1' => eval_memIdealSpanSupMaximalIdealOfBase_of_coeff_lt_one (le_centerSubalgebra_adjoinElement R θ) (mem_centerSubalgebra_adjoinElement R θ) (fun j => MemIdealSpanSupMaximalIdealOfBase.generator j) hgen hH h1') hm hGc h0 h1
  exact ⟨memIdealSpanSupMaximalIdealOfBase_of_isResidueMinpolyLift hRv hgen hθ hm (fun i => ⟨le_centerSubalgebra_adjoinElement R θ (hu i).1, (hu i).2⟩) (fun i => MemIdealSpanSupMaximalIdealOfBase.generator i) hh,
    by rw [subalgebraResidueField_centerSubalgebra_adjoinElement ρ hρ hRv hθ, trdeg_sup_adjoin_of_isAlgebraic halg]⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
