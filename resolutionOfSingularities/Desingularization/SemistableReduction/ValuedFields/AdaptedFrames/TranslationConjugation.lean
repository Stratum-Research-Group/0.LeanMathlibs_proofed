import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ArbitraryBaseChange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}
  {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ)
  (hβ : ∀ m, comparison τ (beta S hj m) = map (g : P →+* P) (beta S hj m))
  (hbl : ∀ a₀, IsInDomain a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockBound S hj (fun m => evalAt (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockBound S hj a₀ c h)
  {σ : Fin j → series j P} (hσ : IsAutomorphism σ) (hτσ : ∀ m, comparison τ (σ m) = X m) (hστ : ∀ m, comparison σ (τ m) = X m)

omit [CompleteSpace P] in
lemma deck_symm_iso (hg : ∀ x, ‖g x‖ = ‖x‖) (x : P) : ‖g.symm x‖ = ‖x‖ := by
  rw [← hg, g.apply_symm_apply]

include hg hτ hσ hτσ in
lemma sign_translate {x : Fin j → P} (hx : IsInDomain x) : (fun i => evalAt (trace g τ x) (σ i)) = fun i => g (x i) := by
  funext i
  rw [show trace g τ x = fun m => evalAt (fun i => g (x i)) (τ m) from rfl,
    ← eval_comp hτ (mem_domain_deck hg hx) (hσ.1 i).1.isBounded, hτσ, SeriesComposition.eval_X]

include hg hτ hσ hστ in
lemma translate_preimage {y : Fin j → P} (hy : IsInDomain y) : trace g τ (fun i => g.symm (evalAt y (σ i))) = y := by
  funext m
  rw [show trace g τ (fun i => g.symm (evalAt y (σ i))) =
      fun m => evalAt (fun i => g (g.symm (evalAt y (σ i)))) (τ m) from rfl]
  simp only [g.apply_symm_apply]
  rw [← eval_comp hσ hy (hτ.1 m).1.isBounded, hστ, SeriesComposition.eval_X]

include hg hσ in
lemma mem_domain_preimage {y : Fin j → P} (hy : IsInDomain y) : IsInDomain fun i => g.symm (evalAt y (σ i)) := fun i => by
  rw [deck_symm_iso hg]; exact mem_domain_eval hσ hy i

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto hg hτ hβ hbl hσ hτσ hστ

theorem conj_apply {D : Fin j → series j P} (hD : IsAutomorphism D) (hDβ : ∀ m, comparison D (beta S hj m) = beta S hj m)
    (hDs : ∀ x, IsInDomain x → IsInSameBlock S hj x fun m => evalAt x (D m)) :
    IsDeckTransformation S hj (fun m => comparison σ (comparison (fun i => map (g : P →+* P) (D i)) (τ m))) ∧
    (∀ m, comparison τ (comparison σ (comparison (fun i => map (g : P →+* P) (D i)) (τ m))) =
      comparison (fun i => map (g : P →+* P) (D i)) (τ m)) ∧
    ∀ x, IsInDomain x → (fun m => evalAt (trace g τ x) (comparison σ (comparison (fun i => map (g : P →+* P) (D i)) (τ m)))) =
      trace g τ fun m => evalAt x (D m) := by
  set gd : Fin j → series j P := fun i => map (g : P →+* P) (D i) with hgd
  have hgdA : IsAutomorphism gd := isAutomorphism_map (g : P →+* P) hg hD
  set C : Fin j → series j P := fun m => comparison σ (comparison gd (τ m)) with hC
  have hCA : IsAutomorphism C := isAutomorphism_comp hσ (isAutomorphism_comp hgdA hτ)
  have key : ∀ x, IsInDomain x → (fun m => evalAt (trace g τ x) (C m)) = trace g τ fun m => evalAt x (D m) := by
    intro x hx; funext m
    rw [hC]; simp only
    rw [eval_comp hσ (mem_domain_translate hg hτ hx) (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.isBounded), sign_translate hg hτ hσ hτσ hx,
      eval_comp hgdA (mem_domain_deck hg hx) (hτ.1 m).1.isBounded]
    rw [show trace g τ (fun m => evalAt x (D m)) = fun m => evalAt (fun i => g (evalAt x (D i))) (τ m) from rfl]
    congr 1; funext i
    rw [hgd]; exact deck_evalAt hg hx (hD.1 i).1.isBounded
  have hCβ : ∀ m, comparison C (beta S hj m) = beta S hj m := by
    intro m
    rw [hC, ← comp_comp hσ (isAutomorphism_comp hgdA hτ) (hasBoundedCoeffs_comparisonMap m), ← comp_comp hgdA hτ (hasBoundedCoeffs_comparisonMap m), hβ,
      hgd, comp_map (g : P →+* P) hg hD (hasBoundedCoeffs_comparisonMap m), hDβ, ← hβ, comp_comp hσ hτ (hasBoundedCoeffs_comparisonMap m),
      funext hστ, SeriesComposition.comp_X_eq_self]
  have hCs : ∀ y, IsInDomain y → IsInSameBlock S hj y fun m => evalAt y (C m) := by
    intro y hy
    have hx := mem_domain_preimage hg hσ hy
    have e := key _ hx
    rw [translate_preimage hg hτ hσ hστ hy] at e
    have := (sameFiber_translate hg hτ hβ hbl hx (mem_domain_eval hD hx)).1 (hDs _ hx)
    rw [translate_preimage hg hτ hσ hστ hy] at this
    rw [e]; exact this
  refine ⟨isDeckTransformation_of_isInSameBlock honto hCA hCβ hCs, fun m => ?_, key⟩
  rw [comp_comp hτ hσ (hasBoundedCoeffs_comp hgdA (hτ.1 m).1.isBounded), funext hτσ, SeriesComposition.comp_X_eq_self]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
