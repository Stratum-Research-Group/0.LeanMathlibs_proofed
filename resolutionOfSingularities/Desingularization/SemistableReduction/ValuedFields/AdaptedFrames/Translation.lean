import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MapCompatibility
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}

noncomputable def trace (g : P ≃ₐ[k] P) (τ : Fin j → series j P) (x : Fin j → P) : Fin j → P :=
  fun m => evalAt (fun i => g (x i)) (τ m)

variable {g : P ≃ₐ[k] P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ)
  (hβ : ∀ m, comparison τ (beta S hj m) = map (g : P →+* P) (beta S hj m))
  (hbl : ∀ a₀, IsInDomain a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
    blockBound S hj (fun m => evalAt (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockBound S hj a₀ c h)
include hg

omit [CompleteSpace P] in
lemma mem_domain_deck {x : Fin j → P} (hx : IsInDomain x) : IsInDomain fun i => g (x i) := fun m => by
  rw [hg]
  exact hx m

include hτ in
lemma mem_domain_translate {x : Fin j → P} (hx : IsInDomain x) : IsInDomain (trace g τ x) := mem_domain_eval hτ (mem_domain_deck hg hx)

lemma deck_evalAt {x : Fin j → P} (hx : IsInDomain x) {f : series j P} (hf : IsBounded f) :
    evalAt (fun i => g (x i)) (map (g : P →+* P) f) = g (evalAt x f) :=
  evalAt_map (g : P →+* P) hg hx hf

include hτ hβ in
lemma comparisonMap_translate {x : Fin j → P} (hx : IsInDomain x) (m : Fin j) :
    evalAt (trace g τ x) (beta S hj m) = g (evalAt x (beta S hj m)) := by
  rw [show trace g τ x = fun m => evalAt (fun i => g (x i)) (τ m) from rfl,
    ← eval_comp hτ (mem_domain_deck hg hx) (hasBoundedCoeffs_comparisonMap m), hβ m, deck_evalAt hg hx (hasBoundedCoeffs_comparisonMap m)]

include hτ hβ hbl in
lemma sameFiber_translate {x y : Fin j → P} (hx : IsInDomain x) (hy : IsInDomain y) :
    IsInSameBlock S hj x y ↔ IsInSameBlock S hj (trace g τ x) (trace g τ y) := by
  have hgs : ∀ c : P, g (g.symm c) = c := fun c => g.apply_symm_apply c
  constructor
  · rintro ⟨⟨-, -, hp⟩, hb⟩
    refine ⟨⟨mem_domain_translate hg hτ hx, mem_domain_translate hg hτ hy, fun m => by
      rw [comparisonMap_translate hg hτ hβ hx, comparisonMap_translate hg hτ hβ hy, hp]⟩, fun r c h => ?_⟩
    have e1 := hbl x hx r (fun s => g.symm (c s)) h
    have e2 := hbl y hy r (fun s => g.symm (c s)) h
    simp only [hgs] at e1 e2
    rw [show trace g τ x = fun m => evalAt (fun i => g (x i)) (τ m) from rfl,
      show trace g τ y = fun m => evalAt (fun i => g (y i)) (τ m) from rfl, e1, e2, hb]
  · rintro ⟨⟨-, -, hp⟩, hb⟩
    refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
    · have := hp m
      rw [comparisonMap_translate hg hτ hβ hx, comparisonMap_translate hg hτ hβ hy] at this
      exact g.injective this
    · have e1 := hbl x hx r c h
      have e2 := hbl y hy r c h
      rw [← e1, ← e2]
      exact hb r _ h

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
