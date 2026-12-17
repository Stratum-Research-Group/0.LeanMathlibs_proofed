import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdjoinAsQuotientOfEvaluations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationGenerators
open Set IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)]
variable {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ} {a : Fin N → RealHahnSeriesField κ}

theorem exists_map_eq_of_coeff_mem {E : IntermediateField k (RealHahnSeriesField κ)} (p : (RealHahnSeriesField κ)[X]) (hp : ∀ i, p.coeff i ∈ E) :
    ∃ pE : E[X], pE.map (algebraMap E (RealHahnSeriesField κ)) = p := by
  have h : p ∈ lifts (algebraMap E (RealHahnSeriesField κ)) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hp n⟩, rfl⟩
  exact h

theorem coe_eval_of_map_eq {E : IntermediateField k (RealHahnSeriesField κ)} {pE : E[X]} {p : (RealHahnSeriesField κ)[X]}
    (h : pE.map (algebraMap E (RealHahnSeriesField κ)) = p) (x : E) : ((pE.eval x : E) : RealHahnSeriesField κ) = p.eval (x : RealHahnSeriesField κ) := by
  rw [← h, eval_map]
  change _ = eval₂ _ (algebraMap E (RealHahnSeriesField κ) x) pE
  rw [eval₂_at_apply]
  rfl

theorem gaussPointFamily_shape_of_algClosed (E : IntermediateField k (RealHahnSeriesField κ))
    (hE : (E : Set (RealHahnSeriesField κ)) = henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a)) (hKE : adjoinParams K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (RealHahnSeriesField κ)) K.val a 1) (Φ : ParameterFamily K a) [IsAlgClosed (RealHahnSeriesField κ)]
    (h3 : HenselianValuations.HenselizationGeneratedByHenselRoot k (RealHahnSeriesField κ) (normValuation (RealHahnSeriesField κ))) : (gaussPointFamily E hE hKE hd hG Φ).HasHenselianShape := by
  classical
  intro x hx1
  have hxh : (x : RealHahnSeriesField κ) ∈ henselization (normValuation (RealHahnSeriesField κ)) (adjoinParams K a) := by rw [← hE]; exact x.2
  obtain ⟨A, G, θ₀, θ, -, hAF, hA1, ⟨hGm, hGA, hθ₀A, hGθ, hG', hθθ₀⟩, hθh, hEqMinpolyMap, hxs⟩ :=
    h3 (adjoinParams K a) {(x : RealHahnSeriesField κ)} (by simpa using hxh)
  have hxF : (x : RealHahnSeriesField κ) ∈ adjoinParams K a ⊔ adjoin k {θ} := hxs _ (by simp)
  have hA1' : ∀ f ∈ A, ‖f‖ ≤ 1 := fun f hf => by
    have h1 := hA1 f hf
    change ‖f‖₊ ≤ 1 at h1
    exact_mod_cast h1
  have hGi : CoeffsNormLeOne G := fun i => hA1' _ (hGA i)
  have hθ₀F : θ₀ ∈ adjoinParams K a := hAF hθ₀A
  have hG'1 : ‖(derivative G).eval θ‖ = 1 := by
    change ‖(derivative G).eval θ‖₊ = 1 at hG'
    rw [← coe_nnnorm, hG']; simp
  have hθθ₀' : ‖θ - θ₀‖ < 1 := by
    change ‖θ - θ₀‖₊ < 1 at hθθ₀
    exact_mod_cast hθθ₀
  obtain ⟨P₁, P₂, hP₁F, hP₁i, hP₂F, hP₂i, hP₂θ, hxe⟩ :=
    exists_eq_eval_div_eval_of_mem_adjoin (adjoinParams K a) hEqMinpolyMap hθh.1 hGi hθ₀F (hA1' _ hθ₀A) hθθ₀' hG'1 hxF hx1
  have hθE : θ ∈ E := by rw [← SetLike.mem_coe, hE]; exact hθh
  have hGE : ∀ i, G.coeff i ∈ adjoinParams K a := fun i => hAF (hGA i)
  obtain ⟨GE, hGE'⟩ := exists_map_eq_of_coeff_mem (E := E) G fun i => hKE (hGE i)
  obtain ⟨P₁E, hP₁E⟩ := exists_map_eq_of_coeff_mem (E := E) P₁ fun i => hKE (hP₁F i)
  obtain ⟨P₂E, hP₂E⟩ := exists_map_eq_of_coeff_mem (E := E) P₂ fun i => hKE (hP₂F i)
  have hc : ∀ {pE : E[X]} {p : (RealHahnSeriesField κ)[X]}, pE.map (algebraMap E (RealHahnSeriesField κ)) = p → ∀ i,
      ((pE.coeff i : E) : RealHahnSeriesField κ) = p.coeff i := fun h i => by rw [← h, coeff_map]; rfl
  refine ⟨⟨θ, hθE⟩, ⟨θ₀, hKE hθ₀F⟩, GE, P₁E, P₂E, fun i => ⟨mem_adjoin_range_of_mem_adjoinParams hKE _ (by
    rw [hc hGE']; exact hGE i), by change ‖((GE.coeff i : E) : RealHahnSeriesField κ)‖ ≤ 1; rw [hc hGE']; exact hGi i⟩,
    fun i => ⟨mem_adjoin_range_of_mem_adjoinParams hKE _ (by rw [hc hP₁E]; exact hP₁F i), by
      change ‖((P₁E.coeff i : E) : RealHahnSeriesField κ)‖ ≤ 1; rw [hc hP₁E]; exact hP₁i i⟩,
    fun i => ⟨mem_adjoin_range_of_mem_adjoinParams hKE _ (by rw [hc hP₂E]; exact hP₂F i), by
      change ‖((P₂E.coeff i : E) : RealHahnSeriesField κ)‖ ≤ 1; rw [hc hP₂E]; exact hP₂i i⟩,
    mem_adjoin_range_of_mem_adjoinParams hKE _ hθ₀F, hA1' _ hθ₀A, hθθ₀', ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (by rw [coe_eval_of_map_eq hGE']; exact hGθ)
  · change ‖(((derivative GE).eval _ : E) : RealHahnSeriesField κ)‖ = 1
    rw [coe_eval_of_map_eq (by rw [← derivative_map, hGE'])]
    exact hG'1
  · change ‖((P₂E.eval _ : E) : RealHahnSeriesField κ)‖ = 1
    rw [coe_eval_of_map_eq hP₂E]
    exact hP₂θ
  · apply Subtype.ext
    rw [IntermediateField.coe_div, coe_eval_of_map_eq hP₁E, coe_eval_of_map_eq hP₂E]
    exact hxe

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
