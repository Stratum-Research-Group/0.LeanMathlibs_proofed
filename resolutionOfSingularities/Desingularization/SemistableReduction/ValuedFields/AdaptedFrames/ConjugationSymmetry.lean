import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TranslationConjugation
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

omit [CompleteSpace P] [IsUltrametricDist P] in
lemma map_comp_symm (f : series j P) : map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp [coeff_map]

omit [CompleteSpace P] [IsUltrametricDist P] in
lemma map_symm_comp (f : series j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp [coeff_map]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto hg hτ hβ hbl hσ hτσ hστ

theorem conj_symm {E : Fin j → series j P} (hE : IsAutomorphism E) (hEβ : ∀ m, comparison E (beta S hj m) = beta S hj m)
    (hEs : ∀ x, IsInDomain x → IsInSameBlock S hj x fun m => evalAt x (E m)) :
    IsDeckTransformation S hj (fun m => map (g.symm : P →+* P) (comparison τ (comparison E (σ m)))) ∧
    (∀ m, comparison (fun i => map (g : P →+* P) (map (g.symm : P →+* P) (comparison τ (comparison E (σ i))))) (τ m) =
      comparison τ (E m)) ∧
    ∀ x, IsInDomain x → trace g τ (fun m => evalAt x (map (g.symm : P →+* P) (comparison τ (comparison E (σ m))))) =
      fun m => evalAt (trace g τ x) (E m) := by
  have hgs := deck_symm_iso hg
  set G : Fin j → series j P := fun m => comparison E (σ m) with hG
  have hGA : IsAutomorphism G := isAutomorphism_comp hE hσ
  set F : Fin j → series j P := fun m => comparison τ (G m) with hF
  have hFA : IsAutomorphism F := isAutomorphism_comp hτ hGA
  set D : Fin j → series j P := fun m => map (g.symm : P →+* P) (F m) with hD
  have hDA : IsAutomorphism D := isAutomorphism_map (g.symm : P →+* P) hgs hFA
  have hFτ : ∀ m, comparison F (τ m) = comparison τ (E m) := by
    intro m
    rw [hF, ← comp_comp hτ hGA (hτ.1 m).1.isBounded, hG, ← comp_comp hE hσ (hτ.1 m).1.isBounded, hστ, SeriesComposition.comp_X]
  have hgD : (fun i => map (g : P →+* P) (D i)) = F := funext fun i => map_comp_symm _
  have hval : ∀ x, IsInDomain x → (fun m => evalAt x (D m)) =
      fun i => g.symm (evalAt (fun m => evalAt (trace g τ x) (E m)) (σ i)) := by
    intro x hx; funext i
    have e1 := evalAt_map (g.symm : P →+* P) hgs (mem_domain_deck hg hx) (hFA.1 i).1.isBounded
    rw [hD]; simp only
    rw [show (fun m => (g.symm : P →+* P) (g (x m))) = x from funext fun m => by simp] at e1
    rw [e1]
    change g.symm (evalAt (fun i => g (x i)) (F i)) = g.symm _
    congr 1
    rw [hF]; simp only
    rw [eval_comp hτ (mem_domain_deck hg hx) (hGA.1 i).1.isBounded, hG]; simp only
    exact eval_comp hE (mem_domain_translate hg hτ hx) (hσ.1 i).1.isBounded
  have hTraceEval : ∀ x, IsInDomain x → trace g τ (fun m => evalAt x (D m)) = fun m => evalAt (trace g τ x) (E m) := by
    intro x hx
    rw [hval x hx]; exact translate_preimage hg hτ hσ hστ (mem_domain_eval hE (mem_domain_translate hg hτ hx))
  have hDβ : ∀ m, comparison D (beta S hj m) = beta S hj m := by
    intro m
    have e1 : beta S hj m = map (g.symm : P →+* P) (map (g : P →+* P) (beta S hj m)) :=
      (map_symm_comp _).symm
    conv_lhs => rw [e1]
    rw [hD, comp_map (g.symm : P →+* P) hgs hFA (hasBoundedCoeffs_map _ hg (hasBoundedCoeffs_comparisonMap m)), ← hβ,
      comp_comp hFA hτ (hasBoundedCoeffs_comparisonMap m), funext hFτ, ← comp_comp hτ hE (hasBoundedCoeffs_comparisonMap m), hEβ, hβ, map_symm_comp]
  have hDs : ∀ x, IsInDomain x → IsInSameBlock S hj x fun m => evalAt x (D m) := by
    intro x hx
    rw [sameFiber_translate hg hτ hβ hbl hx (mem_domain_eval hDA hx), hTraceEval x hx]
    exact hEs _ (mem_domain_translate hg hτ hx)
  refine ⟨isDeckTransformation_of_isInSameBlock honto hDA hDβ hDs, fun m => ?_, hTraceEval⟩
  rw [show (fun i => map (g : P →+* P) (map (g.symm : P →+* P) (comparison τ (comparison E (σ i))))) = F from hgD]
  exact hFτ m

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
