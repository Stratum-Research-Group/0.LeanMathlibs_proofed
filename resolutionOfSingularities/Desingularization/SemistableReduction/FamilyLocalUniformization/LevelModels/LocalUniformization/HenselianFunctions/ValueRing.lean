import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CoeffNormBoundOnClosure
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics.GenericPush.ValueRing
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_norm_coeff_le {L : IntermediateField k Ω} (σ : L →ₐ[k] Ω) {e : ℕ} (x : Fin e → Ω) (R0 : Subring Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (hle : ∀ i, ‖x i‖ ≤ 1) (hσ : ∀ f : L, σ f ∈ Subfield.closure (R0 : Set Ω)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) σ x 1 := by
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]; ext; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.norm_eq_one_of_norm_coeff_le R0 x h hle i]
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]
    rw [eval₂_eq_eval_map]
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.norm_coeff_le_norm_eval_of_mem_closure R0 x h (map (σ : L →+* Ω) p) (fun d => by rw [coeff_map]; exact hσ _) d
    rw [coeff_map] at this
    exact_mod_cast this

theorem apply_mem_of_le_map_comap {M : IntermediateField k Ω} (ψ : M →ₐ[k] Ω) (E : IntermediateField k Ω)
    (hM : M ≤ (E.comap ψ).map M.val) (f : M) : ψ f ∈ E := by
  obtain ⟨y, hy, hyf⟩ := hM f.2
  have : y = f := Subtype.ext hyf
  subst this; exact hy

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

abbrev valueRing (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) : Subring Ω := (eval₂Hom (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2).range

theorem apply_fst_mem_closure_valueRing (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) : P.1 f ∈ Subfield.closure (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueRing Z P : Set Ω) :=
  Subfield.subset_closure ⟨C f, by simp⟩

theorem apply_snd_mem_closure_valueRing (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (i : Fin (Z.m + 1)) : P.2 i ∈ Subfield.closure (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueRing Z P : Set Ω) :=
  Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

def valueField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) : IntermediateField k Ω :=
  (Subfield.closure (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueRing Z P : Set Ω)).toIntermediateField fun r => by
    by_cases h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω r) ≤ 1
    · have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z P (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a)
        ⟨r, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact h)⟩)
      rw [AlgHom.commutes] at this; exact this
    · have hi : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω r⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 h).le
      have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z P (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a)
        ⟨r⁻¹, (Valuation.mem_integer_iff _ _).2 (by rw [Valuation.comap_apply]; exact hi)⟩)
      rw [AlgHom.commutes] at this
      have h2 := Subfield.inv_mem _ this
      have e : algebraMap k Ω r = (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω ⟨r⁻¹, (Valuation.mem_integer_iff _ _).2
          (by rw [Valuation.comap_apply]; exact hi)⟩)⁻¹ := by
        show algebraMap k Ω r = (algebraMap k Ω r⁻¹)⁻¹; rw [map_inv₀, inv_inv]
      rw [e]; exact h2

theorem norm_coeff_le_norm_eval_valueRing (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (s : Fin X.e → Ω) (hgen : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P s) :
    ∀ q : MvPolynomial (Fin X.e) Ω, (∀ d, q.coeff d ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueRing Z P) → ∀ d,
      ‖q.coeff d‖ ≤ ‖eval (fun i => s i * P.2 0) q‖ :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.norm_coeff_le_norm_eval_of_mem_range _ _ fun q d => hgen.2.2 q d

theorem mem_firstChart_of_mem_affineModel (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {g : Ω} (hg : g ∈ Z.A₁) : g ∈ X.C₁.R := by
  show g ∈ (X.C₁.R : Set Ω); rw [Z.hA₁.2]
  exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩

theorem le_of_affineModel_subset (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {T : IntermediateField k Ω} (hA : ∀ g ∈ Z.A₁, g ∈ T) : K ≤ T := by
  intro z hz
  obtain ⟨g, hg, h, hh, rfl⟩ := (Z.hA₁.1.2.2 z).1 hz
  exact div_mem (hA g hg) (hA h hh)

end
end BallDynamics.GenericPush.ValueRing
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
