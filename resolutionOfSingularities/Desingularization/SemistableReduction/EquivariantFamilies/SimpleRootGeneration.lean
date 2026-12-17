import Desingularization.SemistableReduction.EquivariantFamilies.IsometricFamily
import Desingularization.SemistableReduction.EquivariantFamilies.SeparableRootQuotient
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianRootGenerator
open Set IntermediateField Polynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem exists_map_eq_of_coeff_mem {E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (p : (Desingularization.AbsorbingWords.RealHahnSeries κ)[X]) (hp : ∀ i, p.coeff i ∈ E) :
    ∃ pE : E[X], pE.map (algebraMap E (Desingularization.AbsorbingWords.RealHahnSeries κ)) = p := by
  have h : p ∈ lifts (algebraMap E (Desingularization.AbsorbingWords.RealHahnSeries κ)) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hp n⟩, rfl⟩
  exact h

theorem eval_coe_of_map_eq {E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {pE : E[X]} {p : (Desingularization.AbsorbingWords.RealHahnSeries κ)[X]}
    (h : pE.map (algebraMap E (Desingularization.AbsorbingWords.RealHahnSeries κ)) = p) (x : E) : ((pE.eval x : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) = p.eval (x : Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  rw [← h, eval_map]
  change _ = eval₂ _ (algebraMap E (Desingularization.AbsorbingWords.RealHahnSeries κ) x) pE
  rw [eval₂_at_apply]
  rfl

theorem familyOfIsometric_isGeneratedBySimpleRoots (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (hKE : adjoinTuple K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (Φ : IsometricFamily K a) [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
    (h3 : ImmediateExtensions.ExistsHenselianRootGenerator k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) : (familyOfIsometric E hE hKE hd hG Φ).IsHenselianGenerated := by
  classical
  intro x hx1
  have hxh : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.henselization (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := by rw [← hE]; exact x.2
  obtain ⟨A, G, θ₀, θ, -, hAF, hA1, ⟨hGm, hGA, hθ₀A, hGθ, hG', hθθ₀⟩, hθh, hGenMemAdjoin, hxs⟩ :=
    h3 (adjoinTuple K a) {(x : Desingularization.AbsorbingWords.RealHahnSeries κ)} (by simpa using hxh)
  have hxF : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K a ⊔ adjoin k {θ} := hxs _ (by simp)
  have hA1' : ∀ f ∈ A, ‖f‖ ≤ 1 := fun f hf => by
    have h1 := hA1 f hf
    change ‖f‖₊ ≤ 1 at h1
    exact_mod_cast h1
  have hGi : CoeffsNormLeOne G := fun i => hA1' _ (hGA i)
  have hθ₀F : θ₀ ∈ adjoinTuple K a := hAF hθ₀A
  have hG'1 : ‖(derivative G).eval θ‖ = 1 := by
    change ‖(derivative G).eval θ‖₊ = 1 at hG'
    rw [← coe_nnnorm, hG']; simp
  have hθθ₀' : ‖θ - θ₀‖ < 1 := by
    change ‖θ - θ₀‖₊ < 1 at hθθ₀
    exact_mod_cast hθθ₀
  obtain ⟨P₁, P₂, hP₁F, hP₁i, hP₂F, hP₂i, hP₂θ, hxe⟩ :=
    exists_eq_eval_div_eval_of_separable (adjoinTuple K a) hGenMemAdjoin hθh.1 hGi hθ₀F (hA1' _ hθ₀A) hθθ₀' hG'1 hxF hx1
  have hθE : θ ∈ E := by rw [← SetLike.mem_coe, hE]; exact hθh
  have hGE : ∀ i, G.coeff i ∈ adjoinTuple K a := fun i => hAF (hGA i)
  obtain ⟨GE, hGE'⟩ := exists_map_eq_of_coeff_mem (E := E) G fun i => hKE (hGE i)
  obtain ⟨P₁E, hP₁E⟩ := exists_map_eq_of_coeff_mem (E := E) P₁ fun i => hKE (hP₁F i)
  obtain ⟨P₂E, hP₂E⟩ := exists_map_eq_of_coeff_mem (E := E) P₂ fun i => hKE (hP₂F i)
  have hc : ∀ {pE : E[X]} {p : (Desingularization.AbsorbingWords.RealHahnSeries κ)[X]}, pE.map (algebraMap E (Desingularization.AbsorbingWords.RealHahnSeries κ)) = p → ∀ i,
      ((pE.coeff i : E) : Desingularization.AbsorbingWords.RealHahnSeries κ) = p.coeff i := fun h i => by rw [← h, coeff_map]; rfl
  refine ⟨⟨θ, hθE⟩, ⟨θ₀, hKE hθ₀F⟩, GE, P₁E, P₂E, fun i => ⟨mem_adjoin_inclusion_of_mem_adjoinTuple hKE _ (by
    rw [hc hGE']; exact hGE i), by change ‖((GE.coeff i : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ 1; rw [hc hGE']; exact hGi i⟩,
    fun i => ⟨mem_adjoin_inclusion_of_mem_adjoinTuple hKE _ (by rw [hc hP₁E]; exact hP₁F i), by
      change ‖((P₁E.coeff i : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ 1; rw [hc hP₁E]; exact hP₁i i⟩,
    fun i => ⟨mem_adjoin_inclusion_of_mem_adjoinTuple hKE _ (by rw [hc hP₂E]; exact hP₂F i), by
      change ‖((P₂E.coeff i : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ 1; rw [hc hP₂E]; exact hP₂i i⟩,
    mem_adjoin_inclusion_of_mem_adjoinTuple hKE _ hθ₀F, hA1' _ hθ₀A, hθθ₀', ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (by rw [eval_coe_of_map_eq hGE']; exact hGθ)
  · change ‖(((derivative GE).eval _ : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1
    rw [eval_coe_of_map_eq (by rw [← derivative_map, hGE'])]
    exact hG'1
  · change ‖((P₂E.eval _ : E) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1
    rw [eval_coe_of_map_eq hP₂E]
    exact hP₂θ
  · apply Subtype.ext
    rw [IntermediateField.coe_div, eval_coe_of_map_eq hP₁E, eval_coe_of_map_eq hP₂E]
    exact hxe

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
