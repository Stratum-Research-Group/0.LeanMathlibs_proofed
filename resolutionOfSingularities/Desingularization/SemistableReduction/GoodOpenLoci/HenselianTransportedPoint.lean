import Desingularization.SemistableReduction.GoodOpenLoci.IntegerParamsPullback
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.TransportedPoint

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem exists_henselianFunction_transportedPoint_of_mem_adjoin (hv : ∀ f, v f = v' f)
    (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hA1 : ∀ a ∈ A, v' a ≤ 1)
    (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (hk : ∀ a : k, v' (algebraMap k K a) ≤ 1) (α : Fin n → v'.integer) (ui : v'.integer)
    (hui : ui * eval α U₀ = 1) (x : K)
    (hx : x ∈ Algebra.adjoin k (A : Set K)) :
    v' x ≤ 1 ∧ x ∈ B.preimageSubring ∧ ∃ G : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ,
      Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) G ∧ ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
        (h : IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (integerParamsSnoc P α (s 0))),
        B.transportedPoint h x = G (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint P v'.integer) s) := by
  have hU := rename_castSucc_map_subtype U₀
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨g, hg, hW⟩ := hA a ha
    have hT := isHenselianFunction_apply_mem_rangeClosure hv hU B.adm B.gauss hg
    have haMemPreimage : a ∈ B.preimageSubring := by
      change B.W₀ a ∈ B.closureSubring; rw [hW]; exact hT
    refine ⟨hA1 a ha, haMemPreimage, _, isHenselianFunction_comp_pullbackHom α ui U₀ hui hg, fun P s h => ?_⟩
    rw [B.transportedPoint_of_mem_preimageSubring h a haMemPreimage]
    have e : (⟨B.W₀ a, haMemPreimage⟩ : B.closureSubring) = ⟨_, hT⟩ := Subtype.ext hW
    rw [e, evalOnClosure_isHenselianFunction_apply hv hU B.adm B.gauss hg hT h, evalPoint_comp_pullbackHom α ui U₀ hui P s]
  | algebraMap r =>
    refine ⟨hk r, B.algebraMap_mem_preimageSubring r, fun π => π (C (constantInteger hk r)), ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩,
      fun P s h => ?_⟩
    rw [AlgHom.commutes]
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint_constantInteger]
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hxK, G, ⟨a, hG⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, G', ⟨b, hG'⟩, hyG⟩ := hy
    refine ⟨(v'.integer.add_mem hx1 hy1 :), add_mem hxK hyK, _,
      ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hG hG'⟩, fun P s h => ?_⟩
    rw [map_add, hxG P s h, hyG P s h]
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hxK, G, ⟨a, hG⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, G', ⟨b, hG'⟩, hyG⟩ := hy
    refine ⟨(v'.integer.mul_mem hx1 hy1 :), mul_mem hxK hyK, _,
      ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hG hG'⟩, fun P s h => ?_⟩
    rw [map_mul, hxG P s h, hyG P s h]

end

end Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback
