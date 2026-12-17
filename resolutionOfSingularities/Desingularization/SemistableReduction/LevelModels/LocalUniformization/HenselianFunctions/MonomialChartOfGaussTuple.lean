import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSplitByMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ProductChartOfGaussTuple
namespace MonomialChartOfGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_chart_of_eq_isMonomial_iff {K₁ K₂ : IntermediateField k Ω} (h : K₁ = K₂) (D : ValuationChart w K₁) :
    ∃ D' : ValuationChart w K₂, D'.R = D.R ∧ ∀ ψ, D'.IsMonomial ψ ↔ D.IsMonomial ψ := by
  subst h
  exact ⟨D, rfl, fun _ => Iff.rfl⟩

theorem hasMonomialDenominatorsOver_of_ring_eq {K₁ K₂ : IntermediateField k Ω} {D : ValuationChart w K₁} {D' : ValuationChart w K₂} (hR : D'.R = D.R)
    (hM : ∀ ψ, D'.IsMonomial ψ ↔ D.IsMonomial ψ) {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (h : D.HasMonomialDenominatorsOver A) : D'.HasMonomialDenominatorsOver A := by
  refine ⟨hR ▸ h.1, fun f hf => ?_⟩
  obtain ⟨b, hb, hbm, hfb⟩ := h.2 f (hR ▸ hf)
  exact ⟨b, hb, (hM b).2 hbm, hfb⟩

theorem isMonomial_of_le_of_isMonomial_boundaryCoord {K₁ K₂ : IntermediateField k Ω} {C₁ : ValuationChart w K₁} {C₂ : ValuationChart w K₂} (hR : C₁.R ≤ C₂.R)
    (hx : ∀ i, C₂.IsMonomial (C₁.x i)) {ψ : Ω} (h : C₁.IsMonomial ψ) : C₂.IsMonomial ψ := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := h
  exact ((C₂.isMonomial_algebraMap hγ).mul (C₂.isMonomial_of_valuation_eq_one (hR he) he1)).mul (ValuationChart.IsMonomial.prod _ fun i _ => (hx i).zpow _)

theorem hasMonomialDenominatorsOver_of_eq_localizationAtCenter (C : ValuationChart w K) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (h : (C.R : Set Ω) = localizationAtCenter w A) :
    C.HasMonomialDenominatorsOver A := by
  have hAR : A ≤ C.R := fun f hf => by
    show f ∈ (C.R : Set Ω)
    rw [h]
    exact ⟨f, hf, 1, one_mem _, map_one w, (div_one f).symm⟩
  refine ⟨hAR, fun f hf => ?_⟩
  have hf' : f ∈ (C.R : Set Ω) := hf
  rw [h] at hf'
  obtain ⟨g, hg, b, hb, hb1, rfl⟩ := hf'
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  exact ⟨b, hb, C.isMonomial_of_valuation_eq_one (hAR hb) hb1, by rw [div_mul_cancel₀ _ hb0]; exact hg⟩

theorem laurentMonomial_option_elim {r : ℕ} (a : Ω) (x : Fin r → Ω) :
    laurentMonomial (fun o : Option (Fin r) => Option.elim o a x) (fun o => Option.elim o 1 fun _ => 0) = a := by
  simp [laurentMonomial, Fintype.prod_option]

theorem exists_chart_sup_adjoin_of_isGaussVariable_lt_one (hP : ExistsProductChart k Ω w) {L : IntermediateField k Ω} (D : ValuationChart w L) {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω}
    (hA : D.HasMonomialDenominatorsOver A) {a : Ω} (ha : IsGaussVariable w L a) (ha1 : w a < 1) :
    ∃ D' : ValuationChart w (L ⊔ k⟮a⟯), D.R ≤ D'.R ∧ D'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {a}) ∧
      (∀ i, D'.IsMonomial (D.x i)) ∧ D'.IsMonomial a := by
  obtain ⟨D', ⟨hle, hma, hmx, hden, -⟩, hs⟩ := hP L D a ha {fun o => Option.elim o 1 fun _ => 0}
  have hsa := hs _ (Finset.mem_singleton_self _)
  rw [laurentMonomial_option_elim] at hsa
  have haR : a ∈ D'.R := hsa.2.1 ha1.le
  refine ⟨D', hle, ⟨sup_le (hA.1.trans hle) (Algebra.adjoin_le (Set.singleton_subset_iff.2 haR)),
    fun f hf => hden A hA f hf⟩, hmx, hma⟩

theorem range_eq_insert_tail {N : ℕ} (z : Fin (N + 1) → Ω) : Set.range z = insert (z 0) (Set.range (Fin.tail z)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨j.succ, rfl⟩

theorem exists_monomialChart_of_isGaussTuple (hP : ExistsProductChart k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω)
    (hA : C.HasMonomialDenominatorsOver A) : ∀ (N : ℕ) (z : Fin N → Ω) (r : Fin N → ℝ≥0), (∀ i, 0 < r i ∧ r i < 1) →
    IsGaussTuple w K.val z r → ∃ C' : ValuationChart w (K ⊔ adjoin k (Set.range z)), C.R ≤ C'.R ∧
      C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range z)) ∧ (∀ i, C'.IsMonomial (C.x i)) ∧ ∀ i, C'.IsMonomial (z i) := by
  intro N
  induction N with
  | zero =>
    intro z r _ _
    have hK : K = K ⊔ adjoin k (Set.range z) := by simp
    obtain ⟨D, hDR, hDM⟩ := exists_chart_of_eq_isMonomial_iff hK C
    refine ⟨D, hDR.ge, ?_, fun i => (hDM _).2 (C.isMonomial_boundaryCoord i), fun i => i.elim0⟩
    have hA0 : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range z) = A := by
      rw [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq]
    rw [hA0]
    exact hasMonomialDenominatorsOver_of_ring_eq hDR hDM hA
  | succ N ih =>
    intro z r hr hG
    obtain ⟨D₁, hR₁, hden₁, hx₁, hz₁⟩ := ih (Fin.tail z) (Fin.tail r) (fun i => hr i.succ) (isGaussTuple_tail hG)
    have hg := isGaussVariable_head_of_ne_zero hG (hr 0).1.ne'
    have h1 : w (z 0) < 1 := by
      rw [hG.1 0]
      exact (hr 0).2
    obtain ⟨D₂, hR₂, hden₂, hx₂, hz₂⟩ := exists_chart_sup_adjoin_of_isGaussVariable_lt_one hP D₁ hden₁ hg h1
    have hF : (K ⊔ adjoin k (Set.range (Fin.tail z))) ⊔ k⟮z 0⟯ = K ⊔ adjoin k (Set.range z) := by
      rw [range_eq_insert_tail, sup_assoc]
      congr 1
      rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]
    obtain ⟨D, hDR, hDM⟩ := exists_chart_of_eq_isMonomial_iff hF D₂
    have hA' : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range (Fin.tail z)) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {z 0} =
        A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range z) := by
      rw [sup_assoc, ← Algebra.adjoin_union, range_eq_insert_tail, Set.union_comm, ← Set.insert_eq]
    refine ⟨D, hDR ▸ hR₁.trans hR₂, hA' ▸ hasMonomialDenominatorsOver_of_ring_eq hDR hDM hden₂,
      fun i => (hDM _).2 (isMonomial_of_le_of_isMonomial_boundaryCoord hR₂ hx₂ (hx₁ i)), fun i => (hDM _).2 ?_⟩
    refine Fin.cases hz₂ (fun j => ?_) i
    exact isMonomial_of_le_of_isMonomial_boundaryCoord hR₂ hx₂ (hz₁ j)

end MonomialChartOfGaussTuple
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
