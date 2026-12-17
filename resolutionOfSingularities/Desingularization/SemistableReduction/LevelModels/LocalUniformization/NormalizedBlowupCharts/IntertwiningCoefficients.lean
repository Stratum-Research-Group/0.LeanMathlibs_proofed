import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CubeModelDomination
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PresentationChainMapsCoeffsIntoCellAdjoin
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

theorem algHom_apply_eq_of_adjoin_eq_top {k Kc L : Type u} [Field k] [Field Kc] [Algebra k Kc] [CommRing L] [Algebra k L] (S : Set Kc)
    (φ ψ : Kc →ₐ[k] L) (hS : IntermediateField.adjoin k S = ⊤) (h : ∀ f ∈ S, φ f = ψ f) (x : Kc) : φ x = ψ x := by
  have hx : x ∈ IntermediateField.adjoin k S := by rw [hS]; exact IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx =>
      by_cases h0 : x = 0
      · simp [h0]
      · have e1 : φ x⁻¹ * φ x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
        have e2 : ψ x * ψ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        calc φ x⁻¹ = φ x⁻¹ * (ψ x * ψ x⁻¹) := by rw [e2, mul_one]
          _ = (φ x⁻¹ * φ x) * ψ x⁻¹ := by rw [hx]; ring
          _ = ψ x⁻¹ := by rw [e1, one_mul]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem equivMapDomain_finCongr_refl {n : ℕ} (h : n = n) (d : Fin n →₀ ℕ) : Finsupp.equivMapDomain (finCongr h) d = d := by
  ext x; simp

theorem hasCoeffsIn_and_scalesByUnit_of_intertwines {k K₀ Kc K₁ : Type u} [Field k] [Field K₀] [Algebra k K₀] [Field Kc] [Algebra k Kc] [Field K₁]
    [Algebra k K₁] {ι : Type} (ic : K₀ →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K₀ →ₐ[k] K₁) (κ : Kc →ₐ[k] K₁)
    (hgen : IntermediateField.adjoin k (Set.range ic ∪ Set.range μ) = ⊤) (hκ : ∀ f, κ (ic f) = i₁ f)
    {n₀ n₁ n₂ : ℕ} (h₁ : n₁ = n₀) (h₂ : n₂ = n₀) (τ₀ : K₀ → MvPowerSeries (Fin n₀) K₀)
    (τ₁ : K₁ →ₐ[k] MvPowerSeries (Fin n₁) K₁) (τc : Kc →ₐ[k] MvPowerSeries (Fin n₂) Kc)
    (hi₁ : ∀ f d, coeff d (τ₁ (i₁ f)) = i₁ (coeff (Finsupp.equivMapDomain (finCongr h₁) d) (τ₀ f)))
    (hic : ∀ f d, coeff d (τc (ic f)) = ic (coeff (Finsupp.equivMapDomain (finCongr h₂) d) (τ₀ f)))
    (hμ₁ : ∀ b, τ₁ (κ (μ b)) = C (κ (μ b))) (hμc : ∀ b, τc (μ b) = C (μ b)) :
    ∀ (Sc : Set Kc) (B : Set K₁), (∀ g ∈ Sc, κ g ∈ B) →
      (∀ g, HasCoeffsIn Sc (τc g) → HasCoeffsIn B (τ₁ (κ g))) ∧ (∀ x, ScalesByUnit Sc τc x → ScalesByUnit B τ₁ (κ x)) := by
  subst h₁; subst h₂
  simp only [equivMapDomain_finCongr_refl] at hi₁ hic
  have key : ∀ g, τ₁ (κ g) = MvPowerSeries.map (κ : Kc →+* K₁) (τc g) := by
    intro g
    have := algHom_apply_eq_of_adjoin_eq_top (k := k) (Set.range ic ∪ Set.range μ) (τ₁.comp κ) ((MvPowerSeries.mapAlgHom κ).comp τc) hgen
      (by
        rintro f (⟨f, rfl⟩ | ⟨b, rfl⟩)
        · ext d
          simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map, hκ, hi₁, hic]
          exact (hκ _).symm
        · simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, hμ₁, hμc, MvPowerSeries.map_C]
          rfl) g
    simpa [MvPowerSeries.mapAlgHom_apply] using this
  intro Sc B hB
  refine ⟨fun g hg d => ?_, fun x hx => ?_⟩
  · rw [key, MvPowerSeries.coeff_map]; exact hB _ (hg d)
  · obtain ⟨u, hu, hu0, hxu⟩ := hx
    refine ⟨MvPowerSeries.map (κ : Kc →+* K₁) u, fun d => ?_, ?_, ?_⟩
    · rw [MvPowerSeries.coeff_map]; exact hB _ (hu d)
    · rw [MvPowerSeries.constantCoeff_map, hu0, map_one]
    · rw [key, hxu, map_mul, MvPowerSeries.map_C]; rfl

theorem exists_mem_of_forall₂_of_forall₂_of_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {T : β → δ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ} {ds : List δ}, List.Forall₂ P as bs → List.Forall₂ Q as cs →
      List.Forall₂ T bs ds → ∀ x ∈ ds, ∃ a b c, b ∈ bs ∧ c ∈ cs ∧ P a b ∧ Q a c ∧ T b x
  | _, _, _, _, List.Forall₂.nil, _, h, x, hx => by cases h; simp at hx
  | _, _, _, _, List.Forall₂.cons hab hP, List.Forall₂.cons hac hQ, List.Forall₂.cons hbd hT, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, _, List.mem_cons_self, List.mem_cons_self, hab, hac, hbd⟩
      · obtain ⟨a, b, c, hb, hc, h1, h2, h3⟩ := exists_mem_of_forall₂_of_forall₂_of_forall₂ hP hQ hT x hx
        exact ⟨a, b, c, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hc, h1, h2, h3⟩
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PresentationChainMapsCoeffsIntoCellAdjoin
