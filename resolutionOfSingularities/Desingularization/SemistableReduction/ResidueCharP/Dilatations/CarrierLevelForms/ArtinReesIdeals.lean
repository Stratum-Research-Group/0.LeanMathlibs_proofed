import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ClosureIdealOnCharts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterIdealOffBoundary
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationSumIdeal
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem idealMul_eq_coe_mul {R : Subalgebra vk.integer K} {P Q : Submodule R K} {I J : IdealSheaf vk K} (hI : I R = P) (hJ : J R = Q) :
    idealMul I J R = ((P * Q : Submodule R K) : Set K) := by
  unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [hI, hJ]
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 fun f ⟨a, ha, b, hb, hf⟩ => hf ▸ Submodule.mul_mem_mul ha hb
  · exact Submodule.mul_le.2 fun p hp q hq => subset_span ⟨p, hp, q, hq, rfl⟩

theorem idealPow_eq_coe_pow {R : Subalgebra vk.integer K} {P : Submodule R K} {I : IdealSheaf vk K} (hI : I R = P) (N : ℕ) : idealPow I N R = ((P ^ N : Submodule R K) : Set K) := by
  unfold idealPow
  rw [hI, Submodule.span_eq]

theorem exists_idealPow_add_mul_mem_closureIdeal (hNo : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsNoetherianRing A) {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y) {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ)
    {J M : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf Y J) (hM : IsCoherentIdealSheaf Y M) {x : K}
    (kill : ∀ R ∈ Y, R ≤ ξ → (1 : K) ∈ J R → ∀ f ∈ M R, f / x ∈ nonunitsIn ξ → f ∈ idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) M R) :
    ∃ c : ℕ, ∀ R ∈ Y, R ≤ ξ → ∀ n : ℕ, ∀ f ∈ idealMul (idealPow J (n + c)) M R, f / x ∈ nonunitsIn ξ → f ∈ idealMul (idealPow J n) (idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) M) R := by
  obtain ⟨⟨s, hsf, -, hch, hYeq⟩, -⟩ := hY
  have hsub : ∀ A ∈ s, spec A ⊆ Y := fun A hA R hR => by
    rw [hYeq]
    exact Set.mem_biUnion hA hR
  have ex : ∀ A ∈ s, ∃ c : ℕ, ∀ c' ≥ c, ∀ R ∈ spec A, R ≤ ξ → ∀ n : ℕ, ∀ f ∈ idealMul (idealPow J (n + c')) M R, f / x ∈ nonunitsIn ξ →
      f ∈ idealMul (idealPow J n) (idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) M) R := by
    intro A hA
    by_cases hAξ : A ≤ ξ
    · obtain ⟨SJ, hSJf, hSJA, -, hSJ⟩ := hJ A (hch A hA) (hsub A hA)
      obtain ⟨SM, hSMf, hSMA, -, hSM⟩ := hM A (hch A hA) (hsub A hA)
      haveI := hNo A (hch A hA)
      have kill' : ∀ R ∈ spec A, R ≤ ξ → (1 : K) ∈ Submodule.span R SJ → ∀ f ∈ Submodule.span R SM, f / x ∈ nonunitsIn ξ →
          f ∈ Submodule.span R {y | ∃ i ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R, ∃ m ∈ Submodule.span R SM, y = i * m} := by
        intro R hR hRξ h1 f hf hfx
        have := kill R (hsub A hA hR) hRξ (by rw [hSJ R hR]; exact h1) f (by rw [hSM R hR]; exact hf) hfx
        unfold idealMul at this
        rwa [hSM R hR] at this
      obtain ⟨c, hc⟩ := exists_span_pow_add_mul_mem_closureIdeal_of_chart hAξ hξ hSJA hSMA hSMf kill'
      refine ⟨c, fun c' hc' R hR hRξ n f hf hfx => ?_⟩
      have hJR : J R = ((Submodule.span R SJ : Submodule R K) : Set K) := hSJ R hR
      have hMR : M R = ((Submodule.span R SM : Submodule R K) : Set K) := hSM R hR
      rw [idealMul_eq_coe_mul (idealPow_eq_coe_pow hJR _) hMR] at hf
      have hCM : idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) M R = ((Submodule.span R {y | ∃ i ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R, ∃ m ∈ Submodule.span R SM, y = i * m} : Submodule R K) : Set K) := by
        unfold idealMul Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
        rw [hMR]
        rfl
      rw [idealMul_eq_coe_mul (idealPow_eq_coe_pow hJR _) hCM]
      exact hc c' hc' R hR hRξ n f hf hfx
    · exact ⟨0, fun c' _ R hR hRξ => absurd ((le_of_mem_spec hR).trans hRξ) hAξ⟩
  classical
  choose! cA hcA using ex
  refine ⟨hsf.toFinset.sup cA, fun R hR hRξ n f hf hfx => ?_⟩
  rw [hYeq] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hcA A hA _ (Finset.le_sup (hsf.mem_toFinset.2 hA)) R hRA hRξ n f hf hfx

end

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isCoherentIdealSheaf_baseIdeal [Desingularization.PerfectBaseField kk] (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) {X : DilatationContext g} {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) (s d : ℕ) : IsCoherentIdealSheaf X.Y (X.baseIdeal s d) :=
  (hR X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ X.F' X.c' _ hX.set hX.res hX.resV (hAu ⟨X.K', X.A.j, X.F', X.c', hX.pp⟩ X.a s d hX.st)).idl

def MemMulIdealOfJZeroEqTop [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d : ℕ, 1 ≤ s → ∀ x ∈ D.monomialList, ∀ R ∈ X.Y, R ≤ X.ξ → (1 : X.L.FormField) ∈ X.baseIdeal s d R →
    ∀ f ∈ monomialMultipleIdeal X.L X.ξ x R, f / x ∈ nonunitsIn X.ξ → f ∈ idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ) (monomialMultipleIdeal X.L X.ξ x) R

theorem isNoetherianRing_of_isAffineChart (hNo : IsNoetherianRingChartsAtLevels.{u}) {X : DilatationContext g} : ∀ A : Subalgebra X.L.valuation.integer X.L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsNoetherianRing A :=
  fun A hA => hNo kk g g.E₀ X.L.toDiscreteSubfieldOver X.L.FormField A (Or.inl hA.1)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
