import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamily
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}
  {a : Fin N → RealHahnSeriesField κ}

theorem algHom_eq_of_mem_adjoin {E F : Type*} [Field E] [Field F] [Algebra k E] [Algebra k F]
    {s : Set E} (j j' : E →ₐ[k] F) (h : ∀ x ∈ s, j x = j' x) {x : E} (hx : x ∈ adjoin k s) :
    j x = j' x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem exists_move_apply_eq_mul_of_isSemiInvariant (E : IntermediateField k (RealHahnSeriesField κ))
    (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a)) (hKE : adjoinParams K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (RealHahnSeriesField κ)) K.val a 1) (Φ : ParameterFamily K a) {f : K} (hs : Φ.IsSemiInvariant (f : RealHahnSeriesField κ)) :
    ∃ χ : (Fin N → RealHahnSeriesField κ) → RealHahnSeriesField κ, ∀ Q ∈ pointsOverValuation k κ (normAbsoluteValue K), ∀ a' Q',
      (gaussPointFamily E hE hKE hd hG Φ).IsMove true a' Q Q' → Q' f = Q f * χ a' := by
  classical
  obtain ⟨c, hc, hgc⟩ := hs
  have hcE : c ∈ E := hKE ((le_sup_right : adjoin k (range a) ≤ adjoinParams K a) hc)
  set cE : E := ⟨c, hcE⟩
  set aE : Fin N → E := fun i => ⟨a i, param_mem_of_adjoinParams_le hKE i⟩
  have hcA : cE ∈ adjoin k (range aE) := by
    have h1 : adjoin k (range a) ≤ (adjoin k (range aE)).map E.val := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨aE i, subset_adjoin k _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := h1 hc
    have : y = cE := Subtype.ext e
    rwa [← this]
  refine ⟨fun a' => if h : ∃ j : E →ₐ[k] RealHahnSeriesField κ, ∀ i, j (aE i) = a' i then h.choose cE else 0,
    fun Q _ a' Q' hm => ?_⟩
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hm
  have hex : ∃ j : E →ₐ[k] RealHahnSeriesField κ, ∀ i, j (aE i) = a' i := ⟨j, hj3⟩
  show Q' f = Q f * (if h : ∃ j : E →ₐ[k] RealHahnSeriesField κ, ∀ i, j (aE i) = a' i then h.choose cE else 0)
  rw [dif_pos hex, hj4]
  have e1 : ((if true then (gaussPointFamily E hE hKE hd hG Φ).Φ else (gaussPointFamily E hE hKE hd hG Φ).Φ.symm)
      ((gaussPointFamily E hE hKE hd hG Φ).ι f)) = (gaussPointFamily E hE hKE hd hG Φ).ι f * cE :=
    Subtype.ext hgc
  rw [e1, map_mul, hj2]
  congr 1
  exact algHom_eq_of_mem_adjoin j hex.choose (by
    rintro _ ⟨i, rfl⟩; exact (hj3 i).trans (hex.choose_spec i).symm) hcA

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
