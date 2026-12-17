import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendAlongGaussEvaluation
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.IsPresentedFunction Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension
universe u

theorem norm_eq_one_of_norm_sub_one_lt_one {F : Type u} [NormedField F] [IsUltrametricDist F] {x : F} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have key := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
    (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one] at key
  rw [key, max_eq_right h.le]

theorem letterExtendsToAdjoin (k Ω : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : PushedBall.LetterExtendsToAdjoin k Ω := by
  intro κg hB K N a hK hG e ℓ hℓ hgr
  have hK' := hK.adjoinTuple hB.triv a
  have hL : IsFFiniteSubfield (groundComapSubfield κg (adjoinTuple K a)) ∧ ∀ c ∈ κg, ‖c‖ ≤ 1 := ⟨isFFiniteSubfield_groundComapSubfield hK'.isFFiniteSubfield hK'.mem_of_mem_ground, hK.norm_le_one⟩
  refine ⟨⟨fun P s => extendAlongGauss hG ℓ hℓ P s, groundComapSubfield κg (adjoinTuple K a), ⟨hL.1, fun c hc => (hL.2 _ hc : ‖(c : Ω)‖₊ ≤ 1)⟩,
    fun P s hP hs => ?_, fun f hf0 => ?_⟩, rfl, fun P s hP hs => ?_⟩
  · obtain ⟨θ, h1, h2⟩ := ℓ.lnk (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s (fun x => hP _) hs
    refine ⟨θ, h1, fun c hc => ?_⟩
    have hc2 := h2 ⟨c, hK.mem_of_mem_ground _ hc⟩ (by rw [hgr]; exact hc)
    rw [← (extendAlongGauss_spec hG ℓ hℓ P s ⟨hP, hs⟩).1] at hc2
    exact hc2
  · obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl f
    have hq0 : evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) q ≠ 0 := by
      intro h; apply hf0; rw [h, div_zero]
    have hp0 : evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p ≠ 0 := by
      intro h; apply hf0; rw [h, zero_div]
    obtain ⟨cp, hcp, gp, hgp, hvp⟩ := extendAlongGauss_evalTupleHom_eq_mul hG ℓ hℓ hgr hL p hp0
    obtain ⟨cq, hcq, gq, hgq, hvq⟩ := extendAlongGauss_evalTupleHom_eq_mul hG ℓ hℓ hgr hL q hq0
    have h1 : ∀ c : (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer, ‖integerToAmbient (adjoinTuple K a) c - 1‖ < 1 →
        Desingularization.restrict (normValuation Ω) (adjoinTuple K a) (c : adjoinTuple K a) = 1 := fun c hc => by
      change ‖integerToAmbient (adjoinTuple K a) c‖₊ = 1
      exact NNReal.eq (by simpa using norm_eq_one_of_norm_sub_one_lt_one hc)
    have hq1 := h1 cq hcq
    have hi : C (integerInv cq hq1) * C cq - 1 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer e := by
      rw [← map_mul, integerInv_mul, map_one, sub_self]; exact Ideal.zero_mem _
    have hg := mul hgp (inv hgq hi)
    rw [← map_mul] at hg
    refine ⟨cp * integerInv cq hq1, ?_, _, hg, fun P s hP hs => ?_⟩
    · change Desingularization.restrict (normValuation Ω) (adjoinTuple K a) ((cp : adjoinTuple K a) * (cq : adjoinTuple K a)⁻¹) = 1
      rw [map_mul, map_inv₀, h1 cp hcp, hq1, inv_one, mul_one]
    · change extendAlongGauss hG ℓ hℓ P s (_ / _) = _
      rw [map_div₀, map_div₀, hvp P s ⟨hP, hs⟩, hvq P s ⟨hP, hs⟩]
      ring
  · obtain ⟨h1, h2, -⟩ := extendAlongGauss_spec hG ℓ hℓ P s ⟨hP, hs⟩
    refine ⟨h1, fun i f hf => ?_⟩
    have hfe : f = ⟨a i, mem_adjoinTuple K a i⟩ := Subtype.ext hf
    rw [hfe]; exact h2 i

end Desingularization.LogResolution.AdditiveWords
