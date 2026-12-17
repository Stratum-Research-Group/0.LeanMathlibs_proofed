import Desingularization.LogResolution.HahnFieldEmbeddings.ClassComposite
open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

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
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh) {ι : Type}

namespace GaussBase

theorem pointOf_congr {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
    {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K} (B : GaussBase k κ v U)
    {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c c' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (eQ : Q = Q') (ec : c = c') (h : IsAdmissible v U Q c)
    (h' : IsAdmissible v U Q' c') : B.pointOf h = B.pointOf h' := by subst eQ ec; rfl

end GaussBase

namespace WordSetup

variable (Rs : Subring κ) (φ : Rs →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a)

include hc in
theorem mapCoeffsComp_pointComposite {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hy : Desingularization.AbsorbingWords.mkPointClassOver P hP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (Letter ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.pointComposite Λ x P f ∈ coeffSubring Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.pointComposite Λ x P f).coeff (St.pointComposite Λ x P f).order = 1) ∧
      mapCoeffsComp Rs φ hφk (St.pointComposite Λ x P) hm = St.pointComposite Λ x' P := by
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
    have hm : ∀ f, St.pointComposite [] x P f ∈ coeffSubring Rs := fun f => mem_coeffSubring.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffsComp_apply]
    exact mapCoeffs_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.pointComposite Λ x P
    set c := constParams (x ∘ l.1) (aeval x l.2)
    have hQ := St.pointComposite_mem_pointsOver Λ x hP
    have hxi : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y := by rw [St.index_mkPointClassOver_pointComposite hc Λ x hP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : IsAdmissible v St.denominator Q c := St.isAdmissible_constParams hc hQ hxi _ hu0
    have hcR : ∀ i, c i ∈ coeffSubring Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ coeffSubring Rs
        rw [constParams_last]; exact C_mem_coeffSubring (hRaeval l.2).1
      | cast i =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ coeffSubring Rs
        rw [constParams_castSucc]; exact C_mem_coeffSubring (hxR _)
    have hUR : (evalAt Q c St.denominator)⁻¹ ∈ coeffSubring Rs := by
      refine inv_mem_coeffSubring (evalAt_mem_coeffSubring Rs hm hcR _) ha.evalAt_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hxi _ _]
      exact he1
    have hW := St.pointStep_eq_pointOf ha
    have hmem : ∀ f, St.pointComposite (l :: Λ) x P f ∈ coeffSubring Rs := fun f => by
      rw [pointComposite_cons, hW]; exact St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [pointComposite_cons, hW]; exact St.B.exists_mul_leadingCoeff_pointOf_eq_one Rs ha hlc f hf
    · have hQ' := St.pointComposite_mem_pointsOver Λ x' hP
      have hxi' : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ hQ') = S.xi y := by rw [St.index_mkPointClassOver_pointComposite hc Λ x' hP, hy]
      have ha' : IsAdmissible v St.denominator (St.pointComposite Λ x' P) (constParams (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_constParams hc hQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffsComp_pointOf Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffsComp Rs φ hφk (St.pointComposite (l :: Λ) x P) hmem = mapCoeffsComp Rs φ hφk (St.B.pointOf ha)
          (St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, pointComposite_cons, St.pointStep_eq_pointOf ha']
      refine St.B.pointOf_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, constParams_last]
        rw [mapCoeffs_C Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, constParams_castSucc]
        exact (mapCoeffs_C Rs φ (hxR (l.1 i))).trans (congrArg Desingularization.AbsorbingWords.RealHahnSeries.C (hxφ _))

theorem isNear_mapCoeffsComp {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h₁ : Q₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h₂ : Q₂ ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hm₁ : ∀ f, Q₁ f ∈ coeffSubring Rs) (hm₂ : ∀ f, Q₂ f ∈ coeffSubring Rs) (hn : Desingularization.AbsorbingWords.IsNear Q₁ Q₂)
    (h₁' : mapCoeffsComp Rs φ hφk Q₁ hm₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    Desingularization.AbsorbingWords.IsNear (mapCoeffsComp Rs φ hφk Q₁ hm₁) (mapCoeffsComp Rs φ hφk Q₂ hm₂) := by
  obtain ⟨θ, hθ, h⟩ := hn
  refine ⟨θ, hθ, fun f => ?_⟩
  rw [mapCoeffsComp_apply, mapCoeffsComp_apply, ← map_sub]
  refine (norm_mapCoeffs_le Rs φ _).trans ?_
  change ‖Q₂ f - Q₁ f‖ ≤ θ * ‖mapCoeffsComp Rs φ hφk Q₁ hm₁ f‖
  rw [h₁' f, ← h₁ f]
  exact h f

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
