import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.OneAddXPowCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem derivation_eq_of_eq_on_components {j : ℕ} (G : TorusGrading vk K j) (i : K →ₐ[k] K') (D₁ D₂ : K → K')
    (h1a : ∀ x y, D₁ (x + y) = D₁ x + D₁ y) (h2a : ∀ x y, D₂ (x + y) = D₂ x + D₂ y)
    (h1m : ∀ x y, D₁ (x * y) = i x * D₁ y + D₁ x * i y) (h2m : ∀ x y, D₂ (x * y) = i x * D₂ y + D₂ x * i y)
    (hG : ∀ l, ∀ f ∈ G.pc l, D₁ f = D₂ f) : ∀ f, D₁ f = D₂ f := by
  have hsup : ∀ x ∈ ⨆ l, G.pc l, D₁ x = D₂ x := by
    intro x hx
    refine Submodule.iSup_induction (fun l => G.pc l) (motive := fun x => D₁ x = D₂ x) hx
      (fun l x hx => hG l x hx) ?_ (fun x y hx hy => by rw [h1a, h2a, hx, hy])
    have e1 := h1a 0 0
    have e2 := h2a 0 0
    simp only [add_zero] at e1 e2
    have z1 : D₁ 0 = 0 := by linear_combination -e1
    have z2 : D₂ 0 = 0 := by linear_combination -e2
    rw [z1, z2]
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hib : i b ≠ 0 := fun h => hb0 ((map_eq_zero_iff i i.toRingHom.injective).mp h)
  have hab : a = a / b * b := by field_simp
  have e1 := h1m (a / b) b
  have e2 := h2m (a / b) b
  rw [← hab] at e1 e2
  have key : D₁ (a / b) * i b = D₂ (a / b) * i b := by
    linear_combination e2 - e1 + (1 : K') * (hsup a ha) - i (a / b) * (hsup b hb)
  exact mul_right_cancel₀ hib key

theorem coeff_single_isDerivation_of_constantCoeff_eq {σ : Type} [DecidableEq σ] (i : K →ₐ[k] K') (φ : K →ₐ[k] MvPowerSeries σ K')
    (hφ : ∀ f, constantCoeff (φ f) = i f) (t : σ) :
    (∀ x y, coeff (Finsupp.single t 1) (φ (x + y)) =
      coeff (Finsupp.single t 1) (φ x) + coeff (Finsupp.single t 1) (φ y)) ∧
    (∀ x y, coeff (Finsupp.single t 1) (φ (x * y)) =
      i x * coeff (Finsupp.single t 1) (φ y) + coeff (Finsupp.single t 1) (φ x) * i y) := by
  refine ⟨fun x y => by rw [map_add, map_add], fun x y => ?_⟩
  rw [map_mul, coeff_single_one_mul, hφ, hφ]

theorem map_coeff_single_isDerivation {σ : Type} [DecidableEq σ] (i : K →ₐ[k] K') (τ : K →ₐ[k] MvPowerSeries σ K)
    (hτ : ∀ f, constantCoeff (τ f) = f) (t : σ) :
    (∀ x y, i (coeff (Finsupp.single t 1) (τ (x + y))) =
      i (coeff (Finsupp.single t 1) (τ x)) + i (coeff (Finsupp.single t 1) (τ y))) ∧
    (∀ x y, i (coeff (Finsupp.single t 1) (τ (x * y))) =
      i x * i (coeff (Finsupp.single t 1) (τ y)) + i (coeff (Finsupp.single t 1) (τ x)) * i y) := by
  refine ⟨fun x y => by rw [map_add, map_add, map_add], fun x y => ?_⟩
  rw [map_mul, coeff_single_one_mul, hτ, hτ, map_add, map_mul, map_mul]

section
variable {L : Type u} [Field L] [Algebra k L]

theorem coeff_composeExpansions {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L) (τ₂ : L → MvPowerSeries σ₂ L) (f : L)
    (d : σ₁ ⊕ σ₂ →₀ ℕ) : coeff d (composeExpansions τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem sumFinsuppEquivProdFinsupp_single_inl {α β : Type} (a : α) (n : ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl a : α ⊕ β) n) = (Finsupp.single a n, 0) := by
  classical
  ext y
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp only [Finsupp.single_apply, Sum.inl.injEq]
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp

theorem sumFinsuppEquivProdFinsupp_single_inr {α β : Type} (a : β) (n : ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr a : α ⊕ β) n) = (0, Finsupp.single a n) := by
  classical
  ext y
  · rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp
  · rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp only [Finsupp.single_apply, Sum.inr.injEq]

theorem sumFinsuppEquivProdFinsupp_zero {α β : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : α ⊕ β →₀ ℕ) = (0, 0) := by
  ext y <;> simp

theorem constantCoeff_expansionOfList_singleton (q : LocalPresentation vk L) (x : L) : constantCoeff ((expansionOfList [q]).τ x) = x := by
  show constantCoeff (composeExpansions q.τ (fun f => (C f : MvPowerSeries Empty L)) x) = x
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_composeExpansions, sumFinsuppEquivProdFinsupp_zero]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C, q.id0]

theorem coeff_single_inl_expansionOfList_pair (p q : LocalPresentation vk L) (t : Fin p.N) (x : L) :
    coeff (Finsupp.single (Sum.inl t : Fin p.N ⊕ (expansionOfList [q]).σ) 1) ((expansionOfList [p, q]).τ x) =
      coeff (Finsupp.single t 1) (p.τ x) := by
  show coeff _ (composeExpansions p.τ (expansionOfList [q]).τ x) = _
  rw [coeff_composeExpansions, sumFinsuppEquivProdFinsupp_single_inl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expansionOfList_singleton]

theorem coeff_single_inr_expansionOfList_pair (p q : LocalPresentation vk L) (t : Fin q.N) (x : L) :
    coeff (Finsupp.single (Sum.inr (Sum.inl t) : Fin p.N ⊕ (Fin q.N ⊕ Empty)) 1) ((expansionOfList [p, q]).τ x) =
      coeff (Finsupp.single t 1) (q.τ x) := by
  show coeff _ (composeExpansions p.τ (composeExpansions q.τ (fun f => (C f : MvPowerSeries Empty L))) x) = _
  rw [coeff_composeExpansions, sumFinsuppEquivProdFinsupp_single_inr, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, p.id0, coeff_composeExpansions, sumFinsuppEquivProdFinsupp_single_inl]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C]

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
