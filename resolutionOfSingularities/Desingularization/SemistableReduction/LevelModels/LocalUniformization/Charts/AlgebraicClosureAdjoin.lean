import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ResidueTranscendenceDegree
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem essFiniteType_sup {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) (a : Ω) :
    Algebra.EssFiniteType k (K ⊔ k⟮a⟯ : IntermediateField k Ω) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hK ⊢
  obtain ⟨t, ht⟩ := hK
  refine ⟨insert a t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, ht, sup_comm]

theorem logValue_eq_add_mul_of_valuation_eq {f h a : Ω} (h0 : h ≠ 0) (ha : a ≠ 0) {n : ℤ} (hv : w f = w h * w a ^ n) :
    logValue w f = logValue w h + n * logValue w a := by
  have : logValue w f = logValue w (h * a ^ n) := by unfold logValue; rw [hv, map_mul, map_zpow₀]
  rw [this, logValue_mul h0 (zpow_ne_zero _ ha), logValue_zpow]

section
variable {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  {ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ}

theorem hasResidueIn_one {F : Subfield κ} : HasResidueIn ρ F 1 :=
  ⟨by simp, by
    have : (⟨1, by simp⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) = 1 := rfl
    rw [this, map_one]; exact one_mem F⟩

theorem hasResidueIn_pow {F : Subfield κ} {f : Ω} (hf : HasResidueIn ρ F f) (n : ℕ) : HasResidueIn ρ F (f ^ n) := by
  induction n with
  | zero => simpa using hasResidueIn_one
  | succ n ih => rw [pow_succ]; exact hasResidueIn_mul ih hf

theorem hasResidueIn_zpow {F : Subfield κ} {f : Ω} (hf : HasResidueIn ρ F f) (h1 : w f = 1) (n : ℤ) :
    HasResidueIn ρ F (f ^ n) := by
  rcases n with n | n
  · simpa using hasResidueIn_pow hf n
  · rw [zpow_negSucc]
    exact hasResidueIn_inv (hasResidueIn_pow hf _) (by rw [map_pow, h1, one_pow])

variable (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1)

variable (ρ) in
noncomputable def algebraicClosureAdjoin {t : ℕ} (z : Fin t → κ) : Subfield κ :=
  ((algebraicClosure (IntermediateField.adjoin (baseResidueField ρ hρ) (Set.range z)) κ).restrictScalars (baseResidueField ρ hρ)).toSubfield

theorem mem_algebraicClosureAdjoin_iff {t : ℕ} (z : Fin t → κ) {x : κ} :
    x ∈ algebraicClosureAdjoin ρ hρ z ↔ IsAlgebraic (Algebra.adjoin (baseResidueField ρ hρ) (Set.range z)) x := by
  show IsIntegral (IntermediateField.adjoin (baseResidueField ρ hρ) (Set.range z)) x ↔ _
  rw [← isAlgebraic_iff_isIntegral, IntermediateField.isAlgebraic_adjoin_iff]

include hρ

theorem residueTrdeg_le_of_hasResidueIn_algebraicClosureAdjoin
    (hw : (fun {α : Prop} {β : Prop} (_ : α → β) => α)
      (exists_residuesAlgebraicIndependent (k := k) (Ω := Ω) (w := w)))
    (hA : AbhyankarInequality k Ω w) {L : IntermediateField k Ω} (hL : Algebra.EssFiniteType k L)
    {t : ℕ} (z : Fin t → κ) (hgood : ∀ f ∈ L, w f = 1 → HasResidueIn ρ (algebraicClosureAdjoin ρ hρ z) f) :
    residueTrdeg k (restrictValuation w L) ≤ t := by
  obtain ⟨W, hWL, hW⟩ := exists_residuesAlgebraicIndependent hw hA hL
  let W' : Fin _ → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := fun i => ⟨W i, (ResidueIndependence.valuation_eq_one hW i).le⟩
  have hind := (residuesAlgebraicIndependent_iff ρ hρ W').1 hW
  refine le_of_algebraicIndependent_of_isAlgebraic_adjoin _ hind z fun j => ?_
  obtain ⟨_, hal⟩ := hgood _ (hWL j) (ResidueIndependence.valuation_eq_one hW j)
  exact (mem_algebraicClosureAdjoin_iff hρ z).1 hal
end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
