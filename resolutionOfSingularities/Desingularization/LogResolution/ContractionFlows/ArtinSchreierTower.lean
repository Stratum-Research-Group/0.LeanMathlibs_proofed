import Desingularization.LogResolution.ContractionFlows.LevelCoordinates
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {p : ℕ}

lemma isArtinSchreierTower_levelCoords (T : ArtinSchreierTower j P) : ∀ l, IsArtinSchreierTower p l (T.levelCoords p l)
  | 0 => IsArtinSchreierTower.base _ (T.aut 0)
  | l + 1 => IsArtinSchreierTower.step l _ (T.a l) (T.π l) (T.v (l + 1)) (isArtinSchreierTower_levelCoords T l) (T.π_lt l).1 (T.π_lt l).2
      (T.aut (l + 1))

lemma eq_of_subst_eq_of_isArtinSchreierTower [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : subst w f = subst w g) :
    f = g := by
  obtain ⟨hq, hsup, -⟩ := hTL j P hM r w hw
  have h0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hq.1 m).2
  have key := (hsup (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)).2
  rw [subst_sub (hasSubst_of_constantCoeff_eq_zero h0), h, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at key
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) key.symm)

lemma isArtinSchreierTower_map [CharP P p] [CompleteSpace P] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ}
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : IsArtinSchreierTower p r w) (g : P →+* P) (hg : IsIsometric g) :
    IsArtinSchreierTower p r (fun m => map g (w m)) :=
  ((hTL j P hM r w hw).2.2.2 P g hg).1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isAdmissibleSubst_of_coeffNormLeOne {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨fun I => (hw m).1 I, by rw [(hw m).2, norm_zero]; exact hρ⟩

lemma coeffNormLeOne_map_and_constantCoeff_map_eq_zero {g : P →+* P} (hg : IsIsometric g) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) :
    ∀ m, CoeffNormLeOne (map g (w m)) ∧ constantCoeff (map g (w m)) = 0 :=
  fun m => ⟨coeffNormLeOne_map hg (hw m).1, constantCoeff_map_eq_zero g (hw m).2⟩

lemma exists_lt_one_isAdmissibleSubst_three {τ₁ τ₂ τ₃ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁) (h₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₂) (h₃ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₃) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ₁ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ₂ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ₃ := by
  obtain ⟨ρ₁, h01, h11, a₁⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism h₁
  obtain ⟨ρ₂, h02, h12, a₂⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism h₂
  obtain ⟨ρ₃, h03, h13, a₃⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism h₃
  exact ⟨max ρ₁ (max ρ₂ ρ₃), le_max_of_le_left h01, max_lt h11 (max_lt h12 h13),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₁ (le_max_left _ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₂ ((le_max_left _ _).trans (le_max_right _ _)),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₃ ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma comp_subst_eq_subst_map_comp {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : IsIsometric g) {τ τ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map g (w l)) (τ₁ m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (subst w f) = subst (fun l => map g (w l)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₁ f) := by
  obtain ⟨ρ, h0, h1', a, a₁, -⟩ := exists_lt_one_isAdmissibleSubst_three hτ hτ₁ hτ
  have hgw := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg hw
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp a (isAdmissibleSubst_of_coeffNormLeOne hw h0) h0 h1' hf, funext h1,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hgw m).2)]
  have e : (fun m => subst (fun l => map g (w l)) (τ₁ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map g (w l)) (τ₁ m) :=
    funext fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2) _).symm
  rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_coeffNormLeOne hgw h0) a₁ h0 h1' hf]

lemma comp_eq_comp_map_of_conj_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : IsIsometric g) (hinj : ∀ f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f' →
      subst (fun l => map g (w l)) f = subst (fun l => map g (w l)) f' → f = f')
    {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : ∀ m, CoeffNormLeOne (F m) ∧ constantCoeff (F m) = 0) {τ τ₁ τ₂ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁) (hτ₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₂)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map g (w l)) (τ₁ m))
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (subst w (F m)) = subst (fun l => map g (subst w (F l))) (τ₂ m)) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₁ (F m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map g (F l)) (τ₂ m) := by
  obtain ⟨ρ, h0, h1', a, a₁, a₂⟩ := exists_lt_one_isAdmissibleSubst_three hτ hτ₁ hτ₂
  have hgw := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg hw
  have hgF := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg hF
  apply hinj _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp a₁ h0 h1'.le ⟨1, (hF m).1⟩) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_of_coeffNormLeOne hgF h0) h0 h1'.le ⟨1, fun I => (a₂ m).1 I⟩)
  rw [← comp_subst_eq_subst_map_comp hw hg hτ hτ₁ h1 ⟨1, (hF m).1⟩, h2 m]
  have e : (fun l => map g (subst w (F l))) = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l' => map g (w l')) (map g (F l)) :=
    funext fun l => by rw [map_subst (fun m => (hw m).2) g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2)]
  rw [e]
  have hc0 : ∀ l, constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l' => map g (w l')) (map g (F l))) = 0 := fun l => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2)]; exact constantCoeff_subst_eq_zero (fun l => (hgw l).2) (hgF l).2
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc0, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgw l).2)]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_coeffNormLeOne hgw h0) (isAdmissibleSubst_of_coeffNormLeOne hgF h0) h0 h1' ⟨1, fun I => (a₂ m).1 I⟩).symm

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
