import Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentation
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution Desingularization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ClosureEvaluation Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem exists_parametrizedPointMap_of_gaussBase {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
    [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP g p] {e : ℕ} (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e)
    {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}
    (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hG : (∀ a ∈ A, v' a ≤ 1) ∧ ∀ z : K, ∃ a ∈ Algebra.adjoin g (A : Set K), ∃ b ∈ Algebra.adjoin g (A : Set K),
      b ≠ 0 ∧ z = a / b)
    (hA : ∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (hsA : ∀ b, algebraMap g K (tay.s b) ∈ A) (gP : ∀ c : g, ‖B.P₀ (algebraMap g K c)‖ ≤ 1)
    (hl : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ)
    (α : Fin n → v'.integer) (hα : v' ((eval α U₀ : v'.integer) : K) = 1) :
    ∃ ℓ : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ℓ.gr = (algebraMap g K).fieldRange ∧ ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
        (Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) (s 0))),
      ℓ.act P s = B.pointOf h := by
  classical
  obtain ⟨θ, hθ, hl⟩ := hl
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hu0 : ((eval α U₀ : v'.integer) : K) ≠ 0 := fun h => by
    rw [h, map_zero] at hα; exact zero_ne_one hα
  let ui : v'.integer := ⟨((eval α U₀ : v'.integer) : K)⁻¹, by
    show v' _ ≤ 1; rw [map_inv₀, hα, inv_one]⟩
  have hui : ui * eval α U₀ = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
  have hU := rename_castSucc_map_subtype U₀
  have hAG : ∀ a ∈ A, v' a ≤ 1 ∧ B.W₀ a ∈ B.closureSubring ∧ HasHenselRepresentation (g := g) B α a := fun a ha => by
    obtain ⟨G, hg, hW⟩ := hA a ha
    have hT := apply_pointAway_mem_rangeClosure hv hU B.adm B.gauss hg
    have hMemPreimageClosure : a ∈ B.preimageClosure := by
      change B.W₀ a ∈ B.closureSubring; rw [hW]; exact hT
    refine ⟨hG.1 a ha, hMemPreimageClosure, _, isPresentedFunction_comp_pullbackHom _ α ui U₀ hui hg, fun P s h => ?_⟩
    rw [B.pointOf_eq_closureEval_of_mem h a hMemPreimageClosure]
    have e1 : (⟨B.W₀ a, hMemPreimageClosure⟩ : B.closureSubring) = ⟨_, hT⟩ := Subtype.ext hW
    rw [e1, closureEval_apply_eq_of_isPresentedFunction hv hU B.adm B.gauss hg hT h, evalPoint_comp_pullbackHom α ui U₀ hui P s]
  have hel := fun c : g => valuation_le_one_and_mem_preimageClosure_of_mem_adjoin hv B tay hsA gP hθ hl α hα hAG _ ((Algebra.adjoin g (A : Set K)).algebraMap_mem c)
  have hiso : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, IsIsometricPoint v' P → ∀ f, ‖P f‖ = v f := fun hP f => by rw [hv, ← hP f, coe_nnnorm]
  refine ⟨⟨fun P s => if h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
      (chartParams P α (s 0)) then B.pointOf h else P, (algebraMap g K).fieldRange, ⟨isFFiniteSubfield_fieldRange tay, ?_⟩, fun P s hP hs => ?_,
      fun f hf0 => ?_⟩, rfl, fun P s h => dif_pos h⟩
  · rintro _ ⟨c, rfl⟩; exact (hel c).1
  · have hadm := isAdmissible_chartParams hv U₀ α hα (hiso hP) (hs 0)
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨c, rfl⟩
    rw [dif_pos hadm]
    exact (norm_pointOf_sub_le_of_endPoint_mem B (hel c).2.1 hadm).trans (hl c)
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hG.2 f
  have ha0 : a ≠ 0 := by rintro rfl; exact hf0 (zero_div b)
  obtain ⟨fa, hfa0, hfa⟩ := exists_pointOf_eq_mul_one_add_of_mem_adjoin hv hr B tay hsA gP hθ hl α hα hAG a ha ha0
  obtain ⟨fb, hfb0, hfb⟩ := exists_pointOf_eq_mul_one_add_of_mem_adjoin hv hr B tay hsA gP hθ hl α hα hAG b hb hb0
  have h1 : IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (fun _ : MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ => (1 : Desingularization.AbsorbingWords.RealHahnSeries κ)) 1 :=
    IsPresentedFunction.congr (IsPresentedFunction.const 1) (fun π _ => (map_one π).symm)
  refine ⟨1, by simp, fun π => (1 + fa π) * (1 + fb π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have := IsPresentedFunction.mul (IsPresentedFunction.add h1 hfa0) (IsPresentedFunction.inv (IsPresentedFunction.add h1 hfb0) (u := 1) (by simp))
    exact IsPresentedFunction.of_sub_mem this (by simp)
  · have hP' := hiso hP
    have hs0 : ‖s 0‖ ≤ 1 := hs 0
    have hadm := isAdmissible_chartParams hv U₀ α hα hP' hs0
    change (if h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (chartParams P α (s 0))
      then B.pointOf h else P) (a / b) = _
    rw [dif_pos hadm, map_div₀, hfa P s hP' hs0, hfb P s hP' hs0, map_div₀, mul_div_mul_comm,
      div_eq_mul_inv (1 + _)]

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
