import Desingularization.SemistableReduction.EquivariantFamilies.WordOnClasses
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

theorem order_eq_zero_of_norm_eq_one {κ : Type*} [Field κ] {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (h : ‖x‖ = 1) : x.order = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hx] at h
  have := Real.exp_eq_one_iff _ |>.1 h
  linarith

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordBaseData S R sh) {ι : Type}

namespace BaseData

theorem transportedPoint_congr {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
    {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K} (B : BaseData k κ v U)
    {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c c' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (eQ : Q = Q') (ec : c = c') (h : IsAdmissible v U Q c)
    (h' : IsAdmissible v U Q' c') : B.transportedPoint h = B.transportedPoint h' := by subst eQ ec; rfl

end BaseData

namespace WordBaseData

variable (Rs : Subring κ) (φ : Rs →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a)

include hc in
theorem mapCoeffsComp_wordAtPoint {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hy : Desingularization.AbsorbingWords.mkPointClassOver P hP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (ParameterLetter ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.wordAtPoint Λ x P f ∈ seriesWithCoeffsIn Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.wordAtPoint Λ x P f).coeff (St.wordAtPoint Λ x P f).order = 1) ∧
      mapCoeffsComp Rs φ hφk (St.wordAtPoint Λ x P) hm = St.wordAtPoint Λ x' P := by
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
    have hm : ∀ f, St.wordAtPoint [] x P f ∈ seriesWithCoeffsIn Rs := fun f => mem_seriesWithCoeffsIn.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffsComp_apply]
    exact mapCoeffsOfSubring_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.wordAtPoint Λ x P
    set c := constantParameters (x ∘ l.1) (aeval x l.2)
    have hQ := St.wordAtPoint_mem_pointsOver Λ x hP
    have hxi : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y := by rw [St.index_mkPointClassOver_wordAtPoint hc Λ x hP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : IsAdmissible v St.liftedDenominator Q c := St.isAdmissible_constantParameters hc hQ hxi _ hu0
    have hcR : ∀ i, c i ∈ seriesWithCoeffsIn Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show constantParameters (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ seriesWithCoeffsIn Rs
        rw [constantParameters_last]; exact C_mem_seriesWithCoeffsIn (hRaeval l.2).1
      | cast i =>
        show constantParameters (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ seriesWithCoeffsIn Rs
        rw [constantParameters_castSucc]; exact C_mem_seriesWithCoeffsIn (hxR _)
    have hUR : (evalAtPoint Q c St.liftedDenominator)⁻¹ ∈ seriesWithCoeffsIn Rs := by
      refine inv_mem_seriesWithCoeffsIn (evalAtPoint_mem_seriesWithCoeffsIn Rs hm hcR _) ha.evalAtPoint_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hxi _ _]
      exact he1
    have hW := St.applyAtPoint_eq_transportedPoint ha
    have hmem : ∀ f, St.wordAtPoint (l :: Λ) x P f ∈ seriesWithCoeffsIn Rs := fun f => by
      rw [wordAtPoint_cons, hW]; exact St.B.transportedPoint_mem_seriesWithCoeffsIn Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [wordAtPoint_cons, hW]; exact St.B.exists_mul_coeff_order_transportedPoint_eq_one Rs ha hlc f hf
    · have hQ' := St.wordAtPoint_mem_pointsOver Λ x' hP
      have hxi' : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ hQ') = S.xi y := by rw [St.index_mkPointClassOver_wordAtPoint hc Λ x' hP, hy]
      have ha' : IsAdmissible v St.liftedDenominator (St.wordAtPoint Λ x' P) (constantParameters (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_constantParameters hc hQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffsComp_transportedPoint Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffsComp Rs φ hφk (St.wordAtPoint (l :: Λ) x P) hmem = mapCoeffsComp Rs φ hφk (St.B.transportedPoint ha)
          (St.B.transportedPoint_mem_seriesWithCoeffsIn Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, wordAtPoint_cons, St.applyAtPoint_eq_transportedPoint ha']
      refine St.B.transportedPoint_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, constantParameters_last]
        rw [mapCoeffsOfSubring_C Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, constantParameters_castSucc]
        exact (mapCoeffsOfSubring_C Rs φ (hxR (l.1 i))).trans (congrArg Desingularization.AbsorbingWords.RealHahnSeries.C (hxφ _))

theorem isNear_mapCoeffsComp {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h₁ : Q₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h₂ : Q₂ ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hm₁ : ∀ f, Q₁ f ∈ seriesWithCoeffsIn Rs) (hm₂ : ∀ f, Q₂ f ∈ seriesWithCoeffsIn Rs) (hn : Desingularization.AbsorbingWords.IsNear Q₁ Q₂)
    (h₁' : mapCoeffsComp Rs φ hφk Q₁ hm₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    Desingularization.AbsorbingWords.IsNear (mapCoeffsComp Rs φ hφk Q₁ hm₁) (mapCoeffsComp Rs φ hφk Q₂ hm₂) := by
  obtain ⟨θ, hθ, h⟩ := hn
  refine ⟨θ, hθ, fun f => ?_⟩
  rw [mapCoeffsComp_apply, mapCoeffsComp_apply, ← map_sub]
  refine (norm_mapCoeffsOfSubring_le Rs φ _).trans ?_
  change ‖Q₂ f - Q₁ f‖ ≤ θ * ‖mapCoeffsComp Rs φ hφk Q₁ hm₁ f‖
  rw [h₁' f, ← h₁ f]
  exact h f

end WordBaseData

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
