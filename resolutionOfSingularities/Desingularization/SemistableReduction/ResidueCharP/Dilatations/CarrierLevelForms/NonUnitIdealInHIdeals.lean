import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UniformizerFormDivisibility
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealPrincipalityConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealDivision
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialsUnitTimesTerm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartMonomialContraction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceQuotientNormalDomain
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialsAtPointSpan
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidNonzero
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

open Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

private theorem eq_zero_or_exists_add_of_mem_closure {M : Type*} [AddCommMonoid M] {S : Set M} {q : M} (hq : q ∈ AddSubmonoid.closure S) :
    q = 0 ∨ ∃ s ∈ S, ∃ q' ∈ AddSubmonoid.closure S, q = s + q' := by
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => exact Or.inr ⟨x, hx, 0, zero_mem _, (add_zero x).symm⟩
  | zero => exact Or.inl rfl
  | add x y hx hy ihx ihy =>
    rcases ihx with rfl | ⟨s, hs, q', hq', rfl⟩
    · rw [zero_add]; exact ihy
    · exact Or.inr ⟨s, hs, q' + y, add_mem hq' hy, add_assoc _ _ _⟩

private theorem monomial_mem_of_mem_closure_generator {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {D : MonomialData L} {ξ : Subalgebra L.valuation.integer L.FormField} (hD : D.IsAdmissible ξ)
    {q : ℤ × (Fin D.r → ℤ)} (hq : q ∈ AddSubmonoid.closure (Set.range D.q)) : D.monomial q ∈ ξ := by
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hD.mem k
  | zero => rw [MonomialData.monomial, laurentMonomial_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [hD.monomial_add]; exact mul_mem hx hy

private theorem exists_mem_monomialMultipleIdeal_of_not_isUnitIn {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {D : MonomialData L} {ξ R : Subalgebra L.valuation.integer L.FormField} (hD : D.IsAdmissible ξ)
    {y : L.FormField} (hyR : y ∈ R) (hy : y ∈ monomialsAtPoint L ξ) (hn : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ y) : ∃ k, y ∈ monomialMultipleIdeal L ξ (D.generatorMonomial k) R := by
  obtain ⟨q, hu⟩ := hD.lift y hy
  have hy0 : y ≠ 0 := hy.2.1
  have he0 : D.monomial q ≠ 0 := fun h0 => hu.2.1 (by rw [h0, div_zero])
  have heq : D.monomial q = y * (y / D.monomial q)⁻¹ := by field_simp
  have hmem : D.monomial q ∈ ξ := by rw [heq]; exact ξ.mul_mem hy.1 hu.2.2
  rcases eq_zero_or_exists_add_of_mem_closure (hD.gen q hmem) with rfl | ⟨_, ⟨k, rfl⟩, q', hq', rfl⟩
  · exfalso
    apply hn
    have : D.monomial 0 = 1 := by rw [MonomialData.monomial, laurentMonomial_zero]
    rw [this, div_one] at hu
    exact hu
  · refine ⟨k, hyR, fun ν hν _ => ?_⟩
    have h1 : y / D.monomial (D.q k + q') * D.monomial q' ∈ ν := hν.1 (ξ.mul_mem hu.1 (monomial_mem_of_mem_closure_generator hD hq'))
    refine Submodule.mem_span_singleton.2 ⟨⟨_, h1⟩, ?_⟩
    show y / D.monomial (D.q k + q') * D.monomial q' * D.generatorMonomial k = y
    have h2 : D.monomial (D.q k + q') = D.generatorMonomial k * D.monomial q' := hD.monomial_add _ _
    rw [h2] at he0 ⊢
    have := left_ne_zero_of_mul he0
    have := right_ne_zero_of_mul he0
    field_simp

theorem nonUnitIdealLeSpanHIdealsOfPhiEqTop (g : RankOneBase kk) : NonUnitIdealLeSpanHIdealsOfPhiEqTop g := by
  intro A L 𝔰 G Y ξ φ hS D hD R hR hRξ h1 f hf
  have hDG : IsDiscreteBase L.valuation := isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase hDG
  have hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation := varietyProperties_of_isDiscreteBase hDG
  obtain ⟨hRG, -⟩ := hS.mem_good_and_cut_of_one_mem_boundary R hR hRξ h1
  obtain ⟨A', ⟨r, s, m, t, e, z, hA⟩, hRA', hA'G⟩ := hS.gok.lg R hRG
  have hA'R : A' ≤ R := (hB.spec_iff.1 hRA').2.1
  have hA'ξ : A' ≤ ξ := hA'R.trans hRξ
  have hGX : G ⊆ L.formSpace A.variety := hS.gok.op.1
  have hξA' : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' := hV.chart_mem hS.ok.var (hA'G.trans hGX) (hGX hS.memG) hA'ξ
  let 𝔞 : Set (L.E × (Fin r → ℤ)) := {p | p ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p)}
  have h𝔞 : 𝔞 ⊆ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := fun p hp => hp.1
  have hfac : ∀ a b : L.FormField, a ∈ ξ → b ∈ ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (a * b) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ a := by
    intro a b ha hb hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.2.1
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab.2.1
    refine ⟨ha, ha0, ?_⟩
    have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
    rw [this]; exact ξ.mul_mem hb hab.2.2
  have h𝔞i : ∀ p ∈ 𝔞, ∀ p' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (p.1 * p'.1, p.2 + p'.2) ∈ 𝔞 := by
    intro p hp p' hp'
    refine ⟨VerticalResolutionHypotheses.polytopeMonoidNonzero_mul_mem hp.1 hp', fun hu => hp.2 ?_⟩
    rw [monomialTerm_mul] at hu
    exact hfac _ _ (monomialTerm_mem_of_le_of_isLogChartWith L hA hA'ξ hp.1.1) (monomialTerm_mem_of_le_of_isLogChartWith L hA hA'ξ hp'.1) hu
  have hmax : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ ⊆ monomialIdeal L e 𝔞 ξ := by
    rw [hS.str.2]
    refine Submodule.span_le.2 ?_
    rintro x ⟨hxn, hxm⟩
    obtain ⟨q, hq, hq0, hu⟩ := logChartMonomialsUnitTimesTerm_of_logChartFaceIdealPrime logChartFaceIdealPrime kk g g.E₀ A.K L A' r s m t e z hA ξ hξA' x hxm
    have ht0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ≠ 0 := fun h0 => hu.2.1 (by rw [h0, div_zero])
    have hq𝔞 : q ∈ 𝔞 := by
      refine ⟨⟨hq, hq0⟩, fun hut => hxn.2 ?_⟩
      have : x = x / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by field_simp
      rw [this]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul hu hut
    have : x = x / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by field_simp
    rw [this]
    exact Submodule.smul_mem _ (⟨_, hu.1⟩ : ξ) (Submodule.subset_span ⟨q, hq𝔞, rfl⟩)
  have hin : f ∈ (R : Set L.FormField) ∩ monomialIdeal L e 𝔞 ξ := ⟨hf.1, hmax (hf.2 hRξ)⟩
  rw [logChartMonomialContraction_of_logChartFaceIdealPrime logChartFaceIdealPrime kk g g.E₀ A.K L A' r s m t e z hA R hRA' ξ hξA' hRξ 𝔞 h𝔞 h𝔞i] at hin
  refine (Submodule.span_le.2 ?_) hin
  rintro y ⟨p, ⟨hp, u, hu', hpu⟩, rfl⟩
  have hpn : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e p) := by
    intro hup
    apply hpu.2
    rw [monomialTerm_mul]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul hup hu'.2
  obtain ⟨k, hk⟩ := exists_mem_monomialMultipleIdeal_of_not_isUnitIn hD (monomialTerm_mem_of_le_of_isLogChartWith L hA hA'R hp.1) (monomialTerm_mem_monomialsAtPoint L hA hA'ξ hp) hpn
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨k, hk⟩)

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
