import Desingularization.SemistableReduction.GoodOpenLoci.HenselianTransportedPoint
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback
universe u
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.TransportedPoint

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem exists_transportedPoint_eq_mul_one_add_of_mem_adjoin [IsAlgClosed κ] (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hA1 : ∀ a ∈ A, v' a ≤ 1)
    (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (hk : ∀ a : k, v' (algebraMap k K a) ≤ 1) (α : Fin n → v'.integer)
    (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    (ui : v'.integer) (hui : ui * eval α U₀ = 1) (x : K)
    (hx : x ∈ Algebra.adjoin k (A : Set K)) (hx0 : x ≠ 0) :
    ∃ f' : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ,
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) f' 0 ∧
      ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : ∀ f, ‖P f‖ = v f) (hs : ‖s 0‖ ≤ 1),
        B.transportedPoint (isAdmissible_integerParamsSnoc hv U₀ α hα hP hs) x =
          P x * (1 + f' (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint P v'.integer) s)) := by
  obtain ⟨hxV, hKS, G, ⟨a, hG⟩, hGv⟩ := exists_henselianFunction_transportedPoint_of_mem_adjoin hv B hA1 hA hk α ui hui x hx
  let ϖ : v'.integer := ⟨x, hxV⟩
  let f : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ := fun π => G π - π (C ϖ)
  have hf : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) f :=
    ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hG (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C ϖ))))
      (fun π _ => sub_eq_add_neg _ _)⟩
  have := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hP₀ : ∀ r : v'.integer, ‖FormalFlows.restrictPoint B.P₀ v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (B.adm.norm_Q r).trans (hv r))
  have h₁ := isAdmissible_integerParamsSnoc hv U₀ α hα B.adm.norm_Q (B.adm.norm_c (Fin.last n))
  have hθ : ‖f (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n))‖₊ ≤
      ‖B.W₀ x - B.P₀ x‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    have e : f (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n)) =
        B.transportedPoint h₁ x - B.P₀ x := by
      simp only [f]
      rw [← hGv B.P₀ _ h₁]
      simp [Desingularization.HenselianFunctions.evalPoint, FormalFlows.restrictPoint, ϖ]
    rw [e]
    exact norm_transportedPoint_sub_le B h₁ hKS
  have hθϖ : ‖B.W₀ x - B.P₀ x‖₊ < v' (ϖ : K) := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    have := B.sg x hx0
    rwa [B.adm.norm_Q, hv] at this
  obtain ⟨ρ, hρ, hν⟩ := Desingularization.HenselianFunctions.henselianFunctionOverconvergence_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms K v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1 f hf _ _ _ ϖ hP₀
    (isGaussPoint_restrictPoint_last B) hθ hθϖ hr
  obtain ⟨S, hS, hR⟩ := hν 1 (by simpa using hρ)
  obtain ⟨f', hf'0, hf'⟩ := hR v'.integer le_rfl (fun r hr => hS r hr)
  refine ⟨f', hf'0, fun P s hP hs => ?_⟩
  have hiso : ∀ r : v'.integer, ‖FormalFlows.restrictPoint P v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (hP r).trans (hv r))
  have hs' : ∀ i, ‖s i‖ ≤ 1 := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact hs
  have e := hf' (FormalFlows.restrictPoint P v'.integer) s hiso hs'
  have e1 : (FormalFlows.restrictPoint P v'.integer).comp (Subring.inclusion (le_refl v'.integer)) =
      FormalFlows.restrictPoint P v'.integer := RingHom.ext fun _ => rfl
  have e2 : (fun i => FormalFlows.restrictPoint P v'.integer (1 : v'.integer) * s i) = s :=
    funext fun i => by rw [map_one, one_mul]
  rw [e1, e2] at e
  have e3 : f (Desingularization.HenselianFunctions.evalPoint (FormalFlows.restrictPoint P v'.integer) s) =
      B.transportedPoint (isAdmissible_integerParamsSnoc hv U₀ α hα hP hs) x - P x := by
    simp only [f]
    rw [← hGv P s (isAdmissible_integerParamsSnoc hv U₀ α hα hP hs)]
    simp [Desingularization.HenselianFunctions.evalPoint, FormalFlows.restrictPoint, ϖ]
  have e4 : FormalFlows.restrictPoint P v'.integer ϖ = P x := rfl
  rw [e3, e4] at e
  linear_combination e

end

end Desingularization.SemistableReduction.EquivariantActions.IntegerParameterPullback
