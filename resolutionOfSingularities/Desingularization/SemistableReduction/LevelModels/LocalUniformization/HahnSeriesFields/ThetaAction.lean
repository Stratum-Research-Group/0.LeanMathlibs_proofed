import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterActionFolds
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hT : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

section
variable [CompleteSpace (RealHahnSeriesField κ)] [IsAlgClosed (RealHahnSeriesField κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : PointClass k κ (normAbsoluteValue K), MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : PointClass k κ (normAbsoluteValue K), (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : IsEquivariantExtension S R sh u h)
  {e : ℕ} (α : Fin e → Fin (M * N) → k₀)
  (hα : ∀ y₀ j, MvPolynomial.aeval (fun i => algebraMap k₀ κ (α j i)) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → PointClass k κ (normAbsoluteValue K) → PointClass k κ (normAbsoluteValue K))
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
    ((wordEval (h y₀) (fun _ => 1) (fun j i => algebraMap k₀ κ (α j i)) s).1 y).1)
  (ℓ : Fin e → EntireLetter k (restrictValuation (normValuation (RealHahnSeriesField κ)) K) (RealHahnSeriesField κ) 1)
  (hstep : ∀ j P hP (s : RealHahnSeriesField κ), ‖s‖ ≤ 1 → ∃ hQ,
    ((h (pointClass P hP) (fun i => algebraMap k₀ κ (α j i)) (s.coeff 0)).1 ⟨pointClass P hP, rfl⟩).1 =
      pointClass ((ℓ j).act P ![s]) hQ)
  (Θ : EntireLetter k (restrictValuation (normValuation (RealHahnSeriesField κ)) K) (RealHahnSeriesField κ) e)
  (hfold : ∀ P s, IsIsometricPoint (restrictValuation (normValuation (RealHahnSeriesField κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
    Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P)
include hExt hα hΘ hstep hfold

theorem exists_pointClass_theta_act {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) (s : Fin e → RealHahnSeriesField κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ, pointClass (Θ.act P s) hQ = Θb (fun i => (s i).coeff 0) (pointClass P hP) := by
  rw [hfold P s (isIsometricPoint_of_mem_pointsOverValuation hP) hs]
  exact ⟨_, pointClass_foldr_letter_act hExt α hα Θb hΘ ℓ hstep hP s hs⟩

theorem isClose_act_act_add (hadd : ∀ s t y, Θb (s + t) y = Θb s (Θb t y)) {P : K →ₐ[k] RealHahnSeriesField κ}
    (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) (s c : Fin e → RealHahnSeriesField κ) (hs : ∀ i, ‖s i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    IsClose (Θ.act (Θ.act P s) c) (Θ.act P (s + c)) := by
  obtain ⟨h1, e1⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hP s hs
  obtain ⟨h2, e2⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold h1 c hc
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i => norm_add_le_one (hs i) (hc i)
  obtain ⟨h3, e3⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hP (s + c) hsc
  refine isClose_iff_isNear.2 (isNear_of_pointClass_eq (hP := h2) (hQ := h3) ?_)
  rw [e2, e1, e3, ← hadd]
  congr 1
  funext i
  simp only [Pi.add_apply, RealHahnSeriesField.coeff_add]
  ring

theorem exists_not_isClose_act (hne : ∀ y, ∃ s, Θb s y ≠ y) {P : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) :
    ∃ s : Fin e → RealHahnSeriesField κ, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ IsClose P (Θ.act P s) := by
  obtain ⟨sb, hsb⟩ := hne (pointClass P hP)
  refine ⟨fun i => RealHahnSeriesField.C (sb i), fun i => RealHahnSeriesField.norm_C_le_one _, fun hn => hsb ?_⟩
  obtain ⟨h1, e1⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hP _ fun i => RealHahnSeriesField.norm_C_le_one (sb i)
  have e2 : (fun i => (RealHahnSeriesField.C (sb i)).coeff 0) = sb := funext fun i => RealHahnSeriesField.coeff_C_zero _
  rw [e2] at e1
  rw [← e1]
  exact (pointClass_eq_of_isNear hP h1 (isClose_iff_isNear.1 hn)).symm

theorem isClose_act_isMove_of_commute (hC : IsAttachedSystem T S) (t : I) (hgt : S.IsGradedTrivialFamily t)
    (hcomm : ∀ i b s y, S.IsGradedTrivialFamily i → S.IsLegal y b →
      Θb s (S.mv (i, true) b y) = S.mv (i, true) b (Θb s y))
    {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)) {a' : Fin N → RealHahnSeriesField κ} {s : Fin e → RealHahnSeriesField κ}
    (hs : ∀ i, ‖s i‖ ≤ 1) {Q₁ Q₂ : K →ₐ[k] RealHahnSeriesField κ} (h1 : (T t).IsMove true a' Q Q₁)
    (h2 : (T t).IsMove true a' (Θ.act Q s) Q₂) : IsClose (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := mem_pointsOverValuation_of_isMove h1
  obtain ⟨hΘQ, eΘQ⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hQ s hs
  obtain ⟨hΘQ₁, eΘQ₁⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hQ₁ s hs
  have m1 := move_pointClass_of_isMove hC hQ h1
  have m2 := move_pointClass_of_isMove hC hΘQ h2
  refine isClose_iff_isNear.2 (isNear_of_pointClass_eq (hP := hΘQ₁) (hQ := mem_pointsOverValuation_of_isMove h2) ?_)
  rw [eΘQ₁, ← m1, hcomm t _ _ _ hgt (isLegal_of_isMove hC hQ h1), ← eΘQ, m2]

theorem isClose_act_isMove_of_move_eq (hC : IsAttachedSystem T S) (t : I) {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K))
    {a' : Fin N → RealHahnSeriesField κ} {s s' : Fin e → RealHahnSeriesField κ} (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1)
    (hcm : Θb (fun i => (s i).coeff 0) (S.mv (t, true) (fun j => (a' j).coeff 0) (pointClass Q hQ)) =
      S.mv (t, true) (fun j => (a' j).coeff 0) (Θb (fun i => (s' i).coeff 0) (pointClass Q hQ)))
    {Q₁ Q₂ : K →ₐ[k] RealHahnSeriesField κ} (h1 : (T t).IsMove true a' Q Q₁)
    (h2 : (T t).IsMove true a' (Θ.act Q s') Q₂) : IsClose (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := mem_pointsOverValuation_of_isMove h1
  obtain ⟨hΘQ, eΘQ⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hQ s' hs'
  obtain ⟨hΘQ₁, eΘQ₁⟩ := exists_pointClass_theta_act hExt α hα Θb hΘ ℓ hstep Θ hfold hQ₁ s hs
  have m1 := move_pointClass_of_isMove hC hQ h1
  have m2 := move_pointClass_of_isMove hC hΘQ h2
  refine isClose_iff_isNear.2 (isNear_of_pointClass_eq (hP := hΘQ₁) (hQ := mem_pointsOverValuation_of_isMove h2) ?_)
  rw [eΘQ₁, ← m1, hcm, ← eΘQ, m2]

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
