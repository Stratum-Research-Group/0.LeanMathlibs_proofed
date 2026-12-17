import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.WittSeries
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {p : ℕ}

lemma tower_wittSeries (T : Twist j P) : ∀ l, IsTower p l (T.invariantDomain p l)
  | 0 => IsTower.base _ (T.aut 0)
  | l + 1 => IsTower.step l _ (T.a l) (T.π l) (T.v (l + 1)) (tower_wittSeries T l) (T.π_lt l).1 (T.π_lt l).2
      (T.aut (l + 1))

lemma subst_injective [CharP P p] (hTL : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P) {r : ℕ} {w : Fin j → series j P}
    (hw : IsTower p r w) {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) (h : subst w f = subst w g) :
    f = g := by
  obtain ⟨hq, hsup, -⟩ := hTL j P hM r w hw
  have h0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hq.1 m).2
  have hfg := hasBoundedCoeffs_sub hf hg
  have key := (hsup (f - g) hfg).2
  rw [subst_sub (hasSubst h0), h, sub_self, supNorm_zero] at key
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero hfg key.symm)

lemma tower_map [CharP P p] [CompleteSpace P] (hTL : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P) {r : ℕ}
    {w : Fin j → series j P} (hw : IsTower p r w) (g : P →+* P) (hg : iso g) :
    IsTower p r (fun m => map g (w m)) :=
  ((hTL j P hM r w hw).2.2.2 P g hg).1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma admissible_zero {w : Fin j → series j P} (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsAdmissible ρ w := fun m => ⟨fun I => (hw m).1 I, by rw [(hw m).2, norm_zero]; exact hρ⟩

lemma galoisMap_wittSeries {g : P →+* P} (hg : iso g) {w : Fin j → series j P} (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0) :
    ∀ m, IntegralityCondition (map g (w m)) ∧ constantCoeff (map g (w m)) = 0 :=
  fun m => ⟨isIntegral_map hg (hw m).1, coeff_map g (hw m).2⟩

lemma admissible_three {τ₁ τ₂ τ₃ : Fin j → series j P} (h₁ : IsAutomorphism τ₁) (h₂ : IsAutomorphism τ₂) (h₃ : IsAutomorphism τ₃) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ τ₁ ∧ IsAdmissible ρ τ₂ ∧ IsAdmissible ρ τ₃ := by
  obtain ⟨ρ₁, h01, h11, a₁⟩ := isAdmissible_of_isAutomorphism h₁
  obtain ⟨ρ₂, h02, h12, a₂⟩ := isAdmissible_of_isAutomorphism h₂
  obtain ⟨ρ₃, h03, h13, a₃⟩ := isAdmissible_of_isAutomorphism h₃
  exact ⟨max ρ₁ (max ρ₂ ρ₃), le_max_of_le_left h01, max_lt h11 (max_lt h12 h13),
    isAdmissible_mono a₁ (le_max_left _ _), isAdmissible_mono a₂ ((le_max_left _ _).trans (le_max_right _ _)),
    isAdmissible_mono a₃ ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma wellFounded_comparison {w : Fin j → series j P} (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : iso g) {τ τ₁ : Fin j → series j P} (hτ : IsAutomorphism τ) (hτ₁ : IsAutomorphism τ₁)
    (h1 : ∀ m, comparison τ (w m) = subst (fun l => map g (w l)) (τ₁ m)) {f : series j P} (hf : IsBounded f) :
    comparison τ (subst w f) = subst (fun l => map g (w l)) (comparison τ₁ f) := by
  obtain ⟨ρ, h0, h1', a, a₁, -⟩ := admissible_three hτ hτ₁ hτ
  have hgw := galoisMap_wittSeries hg hw
  rw [← comp_eq_subst (fun m => (hw m).2), comp_comp a (admissible_zero hw h0) h0 h1' hf, funext h1,
    ← comp_eq_subst (fun m => (hgw m).2)]
  have e : (fun m => subst (fun l => map g (w l)) (τ₁ m)) = fun m => comparison (fun l => map g (w l)) (τ₁ m) :=
    funext fun m => (comp_eq_subst (fun l => (hgw l).2) _).symm
  rw [e, ← comp_comp (admissible_zero hgw h0) a₁ h0 h1' hf]

lemma conj_level {w : Fin j → series j P} (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : iso g) (hinj : ∀ f f' : series j P, IsBounded f → IsBounded f' →
      subst (fun l => map g (w l)) f = subst (fun l => map g (w l)) f' → f = f')
    {F : Fin j → series j P} (hF : ∀ m, IntegralityCondition (F m) ∧ constantCoeff (F m) = 0) {τ τ₁ τ₂ : Fin j → series j P}
    (hτ : IsAutomorphism τ) (hτ₁ : IsAutomorphism τ₁) (hτ₂ : IsAutomorphism τ₂)
    (h1 : ∀ m, comparison τ (w m) = subst (fun l => map g (w l)) (τ₁ m))
    (h2 : ∀ m, comparison τ (subst w (F m)) = subst (fun l => map g (subst w (F l))) (τ₂ m)) (m : Fin j) :
    comparison τ₁ (F m) = comparison (fun l => map g (F l)) (τ₂ m) := by
  obtain ⟨ρ, h0, h1', a, a₁, a₂⟩ := admissible_three hτ hτ₁ hτ₂
  have hgw := galoisMap_wittSeries hg hw
  have hgF := galoisMap_wittSeries hg hF
  apply hinj _ _ (hasBoundedCoeffs_comp a₁ h0 h1'.le ⟨1, (hF m).1⟩) (hasBoundedCoeffs_comp (admissible_zero hgF h0) h0 h1'.le ⟨1, fun I => (a₂ m).1 I⟩)
  rw [← wellFounded_comparison hw hg hτ hτ₁ h1 ⟨1, (hF m).1⟩, h2 m]
  have e : (fun l => map g (subst w (F l))) = fun l => comparison (fun l' => map g (w l')) (map g (F l)) :=
    funext fun l => by rw [subst_map (fun m => (hw m).2) g, comp_eq_subst (fun l => (hgw l).2)]
  rw [e]
  have hc0 : ∀ l, constantCoeff (comparison (fun l' => map g (w l')) (map g (F l))) = 0 := fun l => by
    rw [comp_eq_subst (fun l => (hgw l).2)]; exact constantCoeff_subst (fun l => (hgw l).2) (hgF l).2
  rw [← comp_eq_subst hc0, ← comp_eq_subst (fun l => (hgw l).2)]
  exact (comp_comp (admissible_zero hgw h0) (admissible_zero hgF h0) h0 h1' ⟨1, fun I => (a₂ m).1 I⟩).symm

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
