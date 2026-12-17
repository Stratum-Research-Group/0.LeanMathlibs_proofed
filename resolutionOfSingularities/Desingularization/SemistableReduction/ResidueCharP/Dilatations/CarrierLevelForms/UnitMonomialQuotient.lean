import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeMonoidNonzero
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

theorem exists_div_eq_unit_mul_monomial_div (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) (hTM : TermMemMonomialIdealImpliesFace.{u}) {A' S ξ : Subalgebra L.valuation.integer L.FormField}
    (hA' : IsLogChartWith L A' t e z) (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hξ : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hSξ : S ≤ ξ) {h h₀ : L.FormField} (hh : h ∈ monomialsAtPoint L S)
    (hh₀ : h₀ ∈ monomialsAtPoint L S) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (h / h₀)) :
    ∃ v μ μ₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S v ∧ μ ∈ monomialsAtPoint L S ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ μ ∧ μ₀ ∈ monomialsAtPoint L S ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ μ₀ ∧ h / h₀ = v * μ / μ₀ := by
  obtain ⟨hPA, -⟩ := hA'.2.2.1
  have hA'S : A' ≤ S := (hB.spec_iff.1 hS).2.1
  have hPS : logChartAlgebra L t e z ≤ S := hPA.trans hA'S
  obtain ⟨q, hq, hq0, hqU⟩ := hLM kk g g.E₀ K L A' r s m t e z hA' S hS h hh
  obtain ⟨q₀, hq₀, hq₀0, hq₀U⟩ := hLM kk g g.E₀ K L A' r s m t e z hA' S hS h₀ hh₀
  have hT := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
  have hT₀ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq₀0
  have hh0 := hh.2.1
  have hh₀0 := hh₀.2.1
  have hqq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀) := by
    have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀ = h / h₀ * (h₀ / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀) / (h / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) := by field_simp
    rw [this]
    exact valuationRing_isUnitIn_div (valuationRing_isUnitIn_mul hU (valuationRing_isUnitIn_mono hSξ hq₀U)) (valuationRing_isUnitIn_mono hSξ hqU)
  let 𝔞 : Set (L.E × (Fin r → ℤ)) := {p | ∃ w ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, p = (q₀.1 * w.1, q₀.2 + w.2)}
  have h𝔞 : 𝔞 ⊆ polytopeMonoidNonzero L.toDiscreteSubfieldOver t := by
    rintro _ ⟨w, hw, rfl⟩
    exact polytopeMonoidNonzero_mul_mem ⟨hq₀, hq₀0⟩ hw
  have h𝔞i : ∀ p ∈ 𝔞, ∀ p' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (p.1 * p'.1, p.2 + p'.2) ∈ 𝔞 := by
    rintro _ ⟨w, hw, rfl⟩ p' hp'
    exact ⟨_, polytopeMonoidNonzero_mul_mem hw hp', Prod.ext (mul_assoc _ _ _) (add_assoc _ _ _)⟩
  have hmem : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ (S : Set L.FormField) ∩ monomialIdeal L e 𝔞 ξ := by
    refine ⟨hPS (monomialTerm_mem_logChartAlgebra hq), ?_⟩
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀ ∈ monomialIdeal L e 𝔞 ξ :=
      Submodule.subset_span ⟨q₀, ⟨_, one_mem_polytopeMonoidNonzero, Prod.ext (mul_one _).symm (add_zero _).symm⟩, rfl⟩
    have h2 := Submodule.smul_mem _ (⟨_, hqq.1⟩ : ξ) h1
    have h3 : (⟨_, hqq.1⟩ : ξ) • Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := div_mul_cancel₀ _ hT₀
    rwa [h3] at h2
  rw [hLC kk g g.E₀ K L A' r s m t e z hA' S hS ξ hξ hSξ 𝔞 h𝔞 h𝔞i] at hmem
  obtain ⟨u₁, hu₁, -, u, hu, w, hw, hrel⟩ := hTM kk g g.E₀ K L A' r s m t e z hA' S hS _ (by intro p hp; exact hp.1) (by
    rintro p ⟨hp, u, hu, hpu⟩ p' hp'
    refine ⟨polytopeMonoidNonzero_mul_mem hp hp', u, hu, ?_⟩
    have := h𝔞i _ hpu p' hp'
    have e1 : ((p.1 * p'.1 * u.1, p.2 + p'.2 + u.2) : L.E × (Fin r → ℤ)) = (p.1 * u.1 * p'.1, p.2 + u.2 + p'.2) :=
      Prod.ext (mul_right_comm _ _ _) (add_right_comm _ _ _)
    rw [e1]; exact this) q ⟨hq, hq0⟩ hmem
  have hrel' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u₁ * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e u = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀ * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e w := by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
    exact congrArg _ hrel
  have hTu₁ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hu₁.1.2
  have hTu := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hu.1.2
  have hm₀U : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (u₁.1 * u.1, u₁.2 + u.2)) := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact valuationRing_isUnitIn_mul (valuationRing_isUnitIn_mono hSξ hu₁.2) hu.2
  refine ⟨(h / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) / (h₀ / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e w, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (u₁.1 * u.1, u₁.2 + u.2), valuationRing_isUnitIn_div hqU hq₀U,
    monomialsAtPoint_mono hPS (monomialTerm_mem_monomialsAtPoint hw), ?_, monomialsAtPoint_mono hPS (monomialTerm_mem_monomialsAtPoint (polytopeMonoidNonzero_mul_mem hu₁.1 hu.1)), hm₀U, ?_⟩
  · have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e w = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q₀ * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (u₁.1 * u.1, u₁.2 + u.2) := by
      rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, div_mul_eq_mul_div, eq_div_iff hT₀, mul_comm, ← hrel', mul_assoc]
    rw [this]; exact valuationRing_isUnitIn_mul hqq hm₀U
  · rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
    have hw0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hw.2
    field_simp
    linear_combination hrel'

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
