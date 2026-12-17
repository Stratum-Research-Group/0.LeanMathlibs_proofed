import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterOfBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EquivariantExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianSetup
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k]
  [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {m : ℕ}

theorem evalAt_paramPoint_rename_castSucc (U₀ : MvPolynomial (Fin m) v'.integer) (α : Fin m → k) (P : K →ₐ[k] RealHahnSeriesField κ)
    (t : RealHahnSeriesField κ) : evalAt P (paramPoint α t) (rename Fin.castSucc (map v'.integer.subtype U₀)) =
      P (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) := by
  rw [evalAt_apply, eval₂_rename]
  change _ = (P : K →+* RealHahnSeriesField κ) (eval₂ (RingHom.id _) _ _)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext i
  simp [paramPoint]

theorem norm_sub_C_coeff_zero_lt_one {s : RealHahnSeriesField κ} (hs : ‖s‖ ≤ 1) : ‖s - RealHahnSeriesField.C (s.coeff 0)‖ < 1 := by
  refine RealHahnSeriesField.norm_lt_one_iff.2 fun δ hδ => ?_
  rcases hδ.lt_or_eq with h | h
  · rw [RealHahnSeriesField.coeff_sub, RealHahnSeriesField.coeff_C_of_ne h.ne, RealHahnSeriesField.norm_le_one_iff.1 hs δ h, sub_zero]
  · subst h
    rw [RealHahnSeriesField.coeff_sub, RealHahnSeriesField.coeff_C_zero, sub_self]

theorem norm_paramPoint_sub_paramsOfConst_le (α : Fin m → k₀) (s : RealHahnSeriesField κ) (i : Fin (m + 1)) :
    ‖paramPoint (fun i => algebraMap k₀ k (α i)) s i - paramsOfConst (fun i => algebraMap k₀ κ (α i)) (s.coeff 0) i‖ ≤
      ‖s - RealHahnSeriesField.C (s.coeff 0)‖ := by
  induction i using Fin.lastCases with
  | last => simp [paramPoint, paramsOfConst_last]
  | cast j => simp [paramPoint, paramsOfConst_castSucc, hT.algebraMap_algebraMap_eq_C_algebraMap]

noncomputable def idLetter (e : ℕ) : ValuationAtlases.EntireLetter k v' (RealHahnSeriesField κ) e where
  act P _ := P
  hf f _ := ⟨1, by simp, fun _ => 1, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_congr (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C 1))
    (fun π _ => by simp), fun P s _ _ => by simp⟩

theorem transformedPoint_eq_of_targetPoint_eq_basePoint {U : MvPolynomial (Fin (m + 1)) K} (B : EvalOnClosure.BaseData k κ v U) {f : K}
    (hf : B.W₀ f = B.P₀ f) {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin (m + 1) → RealHahnSeriesField κ} (h : IsAdmissible v U Q c) :
    B.transformedPoint h f = Q f := by
  have hMemComapClosure : f ∈ B.comapClosure := by
    change B.W₀ f ∈ B.admissibleSubring
    rw [hf]
    exact point_apply_mem_rangeClosure B.adm f
  rw [B.transformedPoint_of_mem_comapClosure h f hMemComapClosure]
  have e : (⟨B.W₀ f, hMemComapClosure⟩ : B.admissibleSubring) = ⟨B.P₀ f, point_apply_mem_rangeClosure B.adm f⟩ := Subtype.ext hf
  rw [e, evalOnClosure_point]

theorem exists_entireLetter_act_eq_transformedPoint (h2 : ExistsLetterOfBaseIntegralConsts.{u}) [IsAlgClosed κ]
    (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (Ũ : MvPolynomial (Fin m) K) (B : EvalOnClosure.BaseData k κ v (rename Fin.castSucc Ũ))
    {U₀ : MvPolynomial (Fin m) v'.integer} (hŨ : Ũ = map v'.integer.subtype U₀) (A : Finset K)
    (hG : GeneratesByIntegral v' k A) (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (α : Fin m → k) (hαi : ∀ i, v' (algebraMap k K (α i)) ≤ 1)
    (hα : v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1) :
    ∃ ℓ : ValuationAtlases.EntireLetter k v' (RealHahnSeriesField κ) 1, ∀ (P : K →ₐ[k] RealHahnSeriesField κ) (s : Fin 1 → RealHahnSeriesField κ)
      (h : IsAdmissible v (rename Fin.castSucc Ũ) P (paramPoint α (s 0))), ℓ.act P s = B.transformedPoint h := by
  subst hŨ
  exact h2 k K κ v v' hv hr m U₀ B A hG hA α hαi hα

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u x
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint

theorem existsWordSpecializationTwoGrounds_of_existsHenselianSetup (h1 : ExistsHenselianSetupTwoGrounds.{u, x}) (h2 : ExistsLetterOfBaseIntegralConsts.{u}) : ExistsWordSpecializationTwoGrounds.{u, x} := by
  intro k₀ k K κ _ _ _ _ _ _ _ _ _ _ hT hinf v v' hv hr I N n E _ _ _ T S hc hHP i₀ j₀ R ρ ρi hρ hρi hMv M
    sh hBal hsh
  classical
  by_cases hne : (pointsOverValuation k κ v).Nonempty
  swap
  · have hY : ¬ Nonempty (PointClass k κ v) := fun ⟨y⟩ => by
      obtain ⟨Q, hQ, -⟩ := y.2
      exact hne ⟨Q, hQ⟩
    refine ⟨fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim, ⟨fun y => (hY ⟨y⟩).elim,
      fun _ y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim,
      fun _ y => (hY ⟨y⟩).elim, fun y => (hY ⟨y⟩).elim⟩, fun α _ => ?_⟩
    exact ⟨idLetter 1, idLetter 1, fun P _ _ _ => HasSameLeadingTerms.refl P, fun P _ _ _ => HasSameLeadingTerms.refl P,
      fun _ _ _ _ => ⟨rfl, rfl⟩, fun P hP => (hne ⟨P, hP⟩).elim,
      fun _ _ _ P hP => (hne ⟨P, hP⟩).elim⟩
  obtain ⟨St, U₀, hŨ, B', A, hPP, hcc, hG, hHV, hinv, hsemi⟩ :=
    h1 k₀ k K κ hinf v v' hv I N n E T S hc hHP i₀ j₀ R ρ ρi hρ hρi hMv M sh hBal hsh hne
  obtain ⟨h, hh, hH⟩ := St.exists_isEquivariantExtension_classMap hinf hc hsh
  refine ⟨St.reducedDenominator hc, h, hh, fun α₁ hα => ?_⟩
  have hαi : ∀ i, v' (algebraMap k K (algebraMap k₀ k (α₁ i))) ≤ 1 := fun i => by
    have h1 := St.hP₀ (algebraMap k K (algebraMap k₀ k (α₁ i)))
    rw [AlgHom.commutes, hv] at h1
    have h2 : ((v' (algebraMap k K (algebraMap k₀ k (α₁ i))) : ℝ)) ≤ 1 :=
      h1 ▸ hT.norm_algebraMap_algebraMap_le_one _
    exact_mod_cast h2
  set αO : Fin (M * N) → groundIntegers k v' := fun i => ⟨algebraMap k₀ k (α₁ i), hαi i⟩ with hαO
  set α : Fin (M * N) → k := fun i => algebraMap k₀ k (α₁ i) with hαdef
  have hα1 : v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1 := by
    have ha := St.isAdmissible_paramsOfConst hc St.hP₀ rfl (α := fun i => algebraMap k₀ κ (α₁ i)) 0 (hα _)
    have e1 : evalAt St.B.P₀ (paramsOfConst (fun i => algebraMap k₀ κ (α₁ i)) 0) St.denominator =
        evalAt St.B.P₀ (paramPoint α 0) St.denominator := by
      rw [St.evalAt_denominator, evalAt_apply, eval₂_rename]
      congr 1
      funext i
      simp [paramPoint, α, hT.algebraMap_algebraMap_eq_C_algebraMap]
    have key : ∀ P : K →ₐ[k] RealHahnSeriesField κ, evalAt P (paramPoint α 0) (rename Fin.castSucc St.Ũ) =
        P (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) := fun P => by
      rw [hŨ, evalAt_paramPoint_rename_castSucc]
    have := ha.norm_U
    rw [e1, WordBaseData.denominator, key, St.hP₀, hv] at this
    exact_mod_cast this
  have hadm : ∀ {Q : K →ₐ[k] RealHahnSeriesField κ}, (∀ f, ‖Q f‖ = v f) → ∀ {t : RealHahnSeriesField κ}, ‖t‖ ≤ 1 →
      IsAdmissible v (rename Fin.castSucc St.Ũ) Q (paramPoint α t) := fun hQ t ht => by
    rw [hŨ]
    exact isAdmissible_paramPoint hv U₀ αO hα1 hQ ht
  have isoP : ∀ {P : K →ₐ[k] RealHahnSeriesField κ}, ValuationAtlases.IsIsometricPoint v' P → ∀ f, ‖P f‖ = v f := fun hP f => by
    rw [hv, ← hP f, coe_nnnorm]
  obtain ⟨ℓ, hℓ⟩ := exists_entireLetter_act_eq_transformedPoint h2 hv hr St.Ũ St.B hŨ A hG (fun f hf => (hHV f hf).1) α hαi hα1
  obtain ⟨ℓi, hℓi⟩ := exists_entireLetter_act_eq_transformedPoint h2 hv hr St.Ũ B' hŨ A hG
    (fun f hf => by rw [hPP, hcc]; exact (hHV f hf).2) α hαi hα1
  refine ⟨ℓ, ℓi, fun P s hP hs => ?_, fun P s hP hs => ?_, fun P s hP hs => ?_,
    fun P hP s hs => ?_, fun f hχ hΦ P hP s hs => ?_⟩
  · rw [hℓ P s (hadm (isoP hP) (hs 0))]
    exact St.B.hasSameLeadingTerms_transformedPoint _
  · rw [hℓi P s (hadm (isoP hP) (hs 0))]
    exact B'.hasSameLeadingTerms_transformedPoint _
  · have h₁ := hadm (isoP hP) (hs 0)
    constructor
    · rw [hℓ P s h₁]
      have h₂ := hadm (St.B.norm_transformedPoint h₁) (hs 0)
      rw [hℓi _ s h₂]
      exact (hinv P _ h₁).1 h₂
    · rw [hℓi P s h₁]
      have h₂ := hadm (B'.norm_transformedPoint h₁) (hs 0)
      rw [hℓ _ s h₂]
      exact (hinv P _ h₁).2 h₂
  · have h₁ := hadm hP hs
    have hQ : ℓ.act P ![s] ∈ pointsOverValuation k κ v := by
      rw [hℓ P ![s] h₁]
      exact fun f => St.B.norm_transformedPoint _ f
    refine ⟨hQ, ?_⟩
    rw [hH (pointClass P hP) _ _ (hα _), St.classMap_eq_of_norm_sub_paramsOfConst_le hc (hα _) hP rfl h₁ (norm_nonneg _) (norm_sub_C_coeff_zero_lt_one hs)
      (norm_paramPoint_sub_paramsOfConst_le α₁ s)]
    exact WordBaseData.pointClass_congr (hℓ P ![s] h₁).symm _ _
  · obtain ⟨e1, e2⟩ := hsemi f hχ hΦ
    have h₁ := hadm hP (hs 0)
    rw [hℓ P s h₁, hℓi P s h₁]
    exact ⟨transformedPoint_eq_of_targetPoint_eq_basePoint St.B e1 h₁, transformedPoint_eq_of_targetPoint_eq_basePoint B' (by rw [hPP]; exact e2) h₁⟩

theorem existsWordSpecializationTwoGrounds : ExistsWordSpecializationTwoGrounds.{u, x} := existsWordSpecializationTwoGrounds_of_existsHenselianSetup existsHenselianSetupTwoGrounds existsLetterOfBaseIntegralConsts

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
