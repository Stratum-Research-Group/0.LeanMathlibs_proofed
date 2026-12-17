import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra
namespace HenselizationSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem localizationAtCenter_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : localizationAtCenter w (localizationAtCenterSubalgebra w B) = localizationAtCenter w B := by
  rw [← coe_centerSubalgebra, ← coe_centerSubalgebra, centerSubalgebra_centerSubalgebra]

theorem localHenselization_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : localHenselization w (localizationAtCenterSubalgebra w B) = localHenselization w B := by
  ext f
  simp only [localHenselization, Set.mem_ofPred_eq, localizationAtCenter_centerSubalgebra]
  constructor
  · rintro ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [← coe_centerSubalgebra, ← centerSubalgebra_sup_centerSubalgebra]
    exact h7
  · rintro ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, ?_⟩
    change f ∈ localizationAtCenterSubalgebra w (localizationAtCenterSubalgebra w B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ})
    rw [centerSubalgebra_sup_centerSubalgebra]
    exact h7

theorem localHenselization_mono {B B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (h : B ≤ B') : localHenselization w B ⊆ localHenselization w B' := by
  rintro f ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨G, θ₀, θ, h1, fun i => centerSubalgebra_mono h (h2 i), centerSubalgebra_mono h h3, h4, h5, h6,
    centerSubalgebra_mono (sup_le_sup_right h _) h7⟩

theorem mem_localHenselization_of_mem_localizationAtCenter {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {f : Ω} (hf : f ∈ localizationAtCenter w B) : f ∈ localHenselization w B := by
  refine ⟨X - C f, f, f, monic_X_sub_C f, fun i => ?_, hf, by simp, by simp, by simp, ?_⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    have h0 : (0 : Ω) ∈ localizationAtCenter w B := (localizationAtCenterSubalgebra w B).zero_mem
    have h1 : (1 : Ω) ∈ localizationAtCenter w B := (localizationAtCenterSubalgebra w B).one_mem
    have hn : -f ∈ localizationAtCenter w B := (localizationAtCenterSubalgebra w B).neg_mem hf
    split_ifs <;> simp_all
  · exact centerSubalgebra_mono le_sup_left hf

theorem mem_localHenselization {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {f : Ω} (hf : f ∈ B) : f ∈ localHenselization w B :=
  mem_localHenselization_of_mem_localizationAtCenter (le_centerSubalgebra B hf)

theorem map_eval_eq_eval_map (f : Ω →+* Ω) (P : Polynomial Ω) (x : Ω) : f (P.eval x) = (P.map f).eval (f x) := by
  rw [eval_map, eval, hom_eval₂, RingHom.comp_id]

structure HenselizationSubalgebra (w : Valuation Ω ℝ≥0) (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) where
  S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω
  coe : (S : Set Ω) = localHenselization w B
  le_one : ∀ f ∈ S, w f ≤ 1
  inv : ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S
  absorb : ∀ B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω, (B' : Set Ω) ⊆ localHenselization w B → localHenselization w B' ⊆ localHenselization w B

theorem nonempty_henselizationSubalgebra (hL : ChartHenselizationIsLocalIdempotent k Ω w) {L : IntermediateField k Ω} (D : ValuationChart w L)
    {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hD : D.R = localizationAtCenterSubalgebra w B) : Nonempty (HenselizationSubalgebra w B) := by
  obtain ⟨⟨S, hS, -, h1, h2⟩, h3⟩ := hL L D
  rw [hD, localHenselization_centerSubalgebra] at hS h3
  exact ⟨⟨S, hS, h1, h2, h3⟩⟩

variable {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω}

theorem HenselizationSubalgebra.le (H : HenselizationSubalgebra w B) : B ≤ H.S := fun f hf => by
  change f ∈ (H.S : Set Ω)
  rw [H.coe]
  exact mem_localHenselization hf

theorem HenselizationSubalgebra.mem_iff (H : HenselizationSubalgebra w B) {f : Ω} : f ∈ H.S ↔ f ∈ localHenselization w B := by
  rw [← H.coe]
  rfl

theorem HenselizationSubalgebra.div_mem_of_valuation_eq_one (H : HenselizationSubalgebra w B) {p q : Ω} (hp : p ∈ H.S) (hq : q ∈ H.S) (h1 : w q = 1) : p / q ∈ H.S := by
  rw [div_eq_mul_inv]
  exact mul_mem hp (H.inv q hq h1)

theorem HenselizationSubalgebra.map_mem_of_mem_localizationAtCenter (H : HenselizationSubalgebra w B) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z) {B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω}
    (hB' : ∀ f ∈ B', g f ∈ H.S) {f : Ω} (hf : f ∈ localizationAtCenter w B') : g f ∈ H.S := by
  obtain ⟨p, hp, q, hq, h1, rfl⟩ := hf
  rw [map_div₀]
  exact H.div_mem_of_valuation_eq_one (hB' p hp) (hB' q hq) (by rw [hg, h1])

theorem HenselizationSubalgebra.map_mem_localHenselization (H : HenselizationSubalgebra w B) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z)
    (hB : ∀ f ∈ B, g f ∈ H.S) {f : Ω} (hf : f ∈ localHenselization w B) : g f ∈ localHenselization w B := by
  obtain ⟨G, θ₀, θ, h1, h2, h3, h4, h5, h6, h7⟩ := hf
  have hc : ∀ z ∈ localizationAtCenter w B, g z ∈ H.S := fun z hz => H.map_mem_of_mem_localizationAtCenter g hg hB hz
  let gr : Ω →+* Ω := (g : Ω ≃+* Ω)
  have hgr : ∀ z, gr z = g z := fun _ => rfl
  apply H.absorb H.S (by rw [H.coe])
  refine ⟨G.map gr, g θ₀, g θ, h1.map gr, fun i => ?_, le_centerSubalgebra _ (hc _ h3), ?_, ?_, ?_, ?_⟩
  · rw [coeff_map, hgr]
    exact le_centerSubalgebra _ (hc _ (h2 i))
  · rw [← hgr, ← map_eval_eq_eval_map, h4, map_zero]
  · rw [derivative_map, ← hgr, ← map_eval_eq_eval_map, hgr, hg, h5]
  · rw [← map_sub, hg]
    exact h6
  · obtain ⟨p, hp, q, hq, hq1, rfl⟩ := h7
    have hm : ∀ z ∈ B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ},
        g z ∈ H.S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {g θ} := by
      intro z hz
      obtain ⟨P, hP, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hz
      refine mem_sup_adjoin_singleton_iff.2 ⟨P.map gr, fun i => ?_, ?_⟩
      · rw [coeff_map, hgr]
        exact hB _ (hP i)
      · rw [← hgr θ, ← map_eval_eq_eval_map]
        rfl
    exact ⟨g p, hm p hp, g q, hm q hq, by rw [hg, hq1], by rw [map_div₀]⟩

end HenselizationSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
