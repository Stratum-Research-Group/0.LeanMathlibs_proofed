import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordPointClassMaps
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

theorem order_eq_zero_of_norm_eq_one {κ : Type*} [Field κ] {x : RealHahnSeriesField κ} (h : ‖x‖ = 1) : x.order = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [RealHahnSeriesField.norm_of_ne_zero hx] at h
  have := Real.exp_eq_one_iff _ |>.1 h
  linarith

section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh) {ι : Type}

namespace BaseData

theorem transformedPoint_congr {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
    {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K} (B : BaseData k κ v U)
    {Q Q' : K →ₐ[k] RealHahnSeriesField κ} {c c' : Fin N → RealHahnSeriesField κ} (eQ : Q = Q') (ec : c = c') (h : IsAdmissible v U Q c)
    (h' : IsAdmissible v U Q' c') : B.transformedPoint h = B.transformedPoint h' := by subst eQ ec; rfl

end BaseData

namespace WordBaseData

variable (Rs : Subring κ) (φ : Rs →+* κ)
  (hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k₀ κ a)

include hc in
theorem mapCoeffComp_wordPoint {y : PointClass k κ v} {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ v) (hy : pointClass P hP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (LetterParams ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.wordPoint Λ x P f ∈ coeffSubring Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.wordPoint Λ x P f).coeff (St.wordPoint Λ x P f).order = 1) ∧
      mapCoeffComp Rs φ hφk (St.wordPoint Λ x P) hm = St.wordPoint Λ x' P := by
  have hRaeval : ∀ q : MvPolynomial ι ℤ, aeval x q ∈ Rs ∧
      ∀ h : aeval x q ∈ Rs, φ ⟨_, h⟩ = aeval x' q := fun q => by
    let xs : ι → Rs := fun i => ⟨x i, hxR i⟩
    have e1 : (Rs.subtype) (aeval xs q) = aeval x q :=
      (MvPolynomial.comp_aeval_apply (f := xs) (Rs.subtype.toIntAlgHom) q).trans (by rfl)
    have e2 : φ (aeval xs q) = aeval x' q := by
      have := MvPolynomial.comp_aeval_apply (f := xs) (φ.toIntAlgHom) q
      refine this.trans ?_
      have e3 : (fun i => φ.toIntAlgHom (xs i)) = x' := funext fun i => hxφ i
      rw [e3]
    refine ⟨e1 ▸ (aeval xs q).2, fun h => ?_⟩
    rw [← e2]; congr 1; exact Subtype.ext e1.symm
  intro Λ
  induction Λ with
  | nil =>
    intro _ _
    have hm : ∀ f, St.wordPoint [] x P f ∈ coeffSubring Rs := fun f => mem_coeffSubring.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffComp_apply]
    exact mapCoeffSubring_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.wordPoint Λ x P
    set c := paramsOfConst (x ∘ l.1) (aeval x l.2)
    have hQ := St.wordPoint_mem Λ x hP
    have hxi : S.xi (pointClass Q hQ) = S.xi y := by rw [St.grade_pointClass_wordPoint hc Λ x hP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : IsAdmissible v St.denominator Q c := St.isAdmissible_paramsOfConst hc hQ hxi _ hu0
    have hcR : ∀ i, c i ∈ coeffSubring Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show paramsOfConst (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ coeffSubring Rs
        rw [paramsOfConst_last]; exact C_mem_coeffSubring (hRaeval l.2).1
      | cast i =>
        show paramsOfConst (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ coeffSubring Rs
        rw [paramsOfConst_castSucc]; exact C_mem_coeffSubring (hxR _)
    have hUR : (evalAt Q c St.denominator)⁻¹ ∈ coeffSubring Rs := by
      refine inv_mem_coeffSubring (evalAt_mem_coeffSubring Rs hm hcR _) ha.evalAt_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_zero_evalAt hc y hQ hxi _ _]
      exact he1
    have hW := St.stepPoint_eq_transformedPoint ha
    have hmem : ∀ f, St.wordPoint (l :: Λ) x P f ∈ coeffSubring Rs := fun f => by
      rw [wordPoint_cons, hW]; exact St.B.transformedPoint_mem_coeffSubring Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [wordPoint_cons, hW]; exact St.B.exists_mul_leadingCoeff_transformedPoint_eq_one Rs ha hlc f hf
    · have hQ' := St.wordPoint_mem Λ x' hP
      have hxi' : S.xi (pointClass _ hQ') = S.xi y := by rw [St.grade_pointClass_wordPoint hc Λ x' hP, hy]
      have ha' : IsAdmissible v St.denominator (St.wordPoint Λ x' P) (paramsOfConst (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_paramsOfConst hc hQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffComp_transformedPoint Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffComp Rs φ hφk (St.wordPoint (l :: Λ) x P) hmem = mapCoeffComp Rs φ hφk (St.B.transformedPoint ha)
          (St.B.transformedPoint_mem_coeffSubring Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, wordPoint_cons, St.stepPoint_eq_transformedPoint ha']
      refine St.B.transformedPoint_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, paramsOfConst_last]
        rw [mapCoeffSubring_C Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, paramsOfConst_castSucc]
        exact (mapCoeffSubring_C Rs φ (hxR (l.1 i))).trans (congrArg RealHahnSeriesField.C (hxφ _))

theorem isNear_mapCoeffComp {Q₁ Q₂ : K →ₐ[k] RealHahnSeriesField κ} (h₁ : Q₁ ∈ pointsOverValuation k κ v) (h₂ : Q₂ ∈ pointsOverValuation k κ v)
    (hm₁ : ∀ f, Q₁ f ∈ coeffSubring Rs) (hm₂ : ∀ f, Q₂ f ∈ coeffSubring Rs) (hn : IsNear Q₁ Q₂)
    (h₁' : mapCoeffComp Rs φ hφk Q₁ hm₁ ∈ pointsOverValuation k κ v) :
    IsNear (mapCoeffComp Rs φ hφk Q₁ hm₁) (mapCoeffComp Rs φ hφk Q₂ hm₂) := by
  obtain ⟨θ, hθ, h⟩ := hn
  refine ⟨θ, hθ, fun f => ?_⟩
  rw [mapCoeffComp_apply, mapCoeffComp_apply, ← map_sub]
  refine (norm_mapCoeffSubring_le Rs φ _).trans ?_
  change ‖Q₂ f - Q₁ f‖ ≤ θ * ‖mapCoeffComp Rs φ hφk Q₁ hm₁ f‖
  rw [h₁' f, ← h₁ f]
  exact h f

end WordBaseData

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
