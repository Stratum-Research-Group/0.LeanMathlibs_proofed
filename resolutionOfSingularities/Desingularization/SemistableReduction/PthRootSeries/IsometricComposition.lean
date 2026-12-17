import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierTower
import Desingularization.SemistableReduction.PthRootSeries.BaseMapBaseChange
import Desingularization.SemistableReduction.TaylorPolydiscs.IsometricCoefficientMap
import Desingularization.SemistableReduction.TaylorPolydiscs.ScalarExtensionMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isIsometric_symm {g : P ≃+* P} (hg : IsIsometric g) : IsIsometric g.symm := fun x => by
  have := hg (g.symm x)
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

lemma map_symm_map (g : P ≃+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I
  simp

lemma map_mem_openUnitDisc_of_isIsometric {g : P ≃+* P} (hg : IsIsometric g) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (a l) :=
  fun l => by
    rw [hg]
    exact ha l

lemma exists_lt_one_admissible_bound {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ₁, h01, h11, a₁⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ₂, h02, h12, a₂⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact ⟨max ρ₁ ρ₂, le_max_of_le_left h01, max_lt h11 h12, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₁ (le_max_left _ _),
    fun m => (a₂ m).trans (le_max_right _ _)⟩

lemma evalAt_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)) f := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := exists_lt_one_admissible_bound hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hρ hf

theorem evalAt_comp_point_of_comp_eq_subst_map {g : P ≃+* P} (hg : IsIsometric g) {τ τ' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ')
    (hw : ∀ m, CoeffsNormLeOne (w m) ∧ constantCoeff (w m) = 0)
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map (g : P →+* P) (w l)) (τ' m))
    {a₀ a : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hτa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m) :
    ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (w l))) (τ' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) := by
  intro m
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  have hga := map_mem_openUnitDisc_of_isIsometric hg ha₀
  have e1 := evalAt_comp hτ hga (f := w m) ⟨1, (hw m).1⟩
  simp only [hτa] at e1
  rw [h m] at e1
  rw [← e1, BaseChangeJacobian.evalAt_subst (fun l => coeffsNormLeOne_map_and_constantCoeff_map hg' hw l) hga ⟨1, (hτ'.1 m).1⟩]
  congr 1
  funext l
  exact (RecenteredComposition.evalAt_map (g : P →+* P) hg' ha₀ ⟨1, (hw l).1⟩).symm

lemma comp_comp_eq_self_of_comp_eq_X {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = f := by
  obtain ⟨ρ, h0, h1, a, b, -⟩ := exists_common_adm_of_three_isAut hτ hσ hτ
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp b a h0 h1 hf, funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

lemma comp_map_symm_eq_map_symm_comp_map {g : P ≃+* P} (hg : IsIsometric g) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map (g.symm : P →+* P) (σ m)) f =
      map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (g : P →+* P) f)) := by
  have hgs : IsIsometric (g.symm : P →+* P) := fun x => isIsometric_symm hg x
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  obtain ⟨ρ, h0, h1, a⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  rw [AdmissibleSubstitutions.map_comp _ hgs a h0 h1 (AdmissibleSubstitutions.isBounded_map _ hg' hf), map_symm_map]

theorem exists_preserves_symm {p : ℕ} {T : ArtinSchreierTower j P} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {g : P ≃+* P}
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hK : T.Preserves p β g τ)
    (hW : ∀ i m, CoeffsNormLeOne (T.levelCoords p i m) ∧ constantCoeff (T.levelCoords p i m) = 0) :
    ∃ τ₂, T.Preserves p β g.symm τ₂ ∧ ∀ a₀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m) →
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g.symm (a l)) (τ₂ m) = a₀ m := by
  obtain ⟨hg, hτ, hβτ, hlev⟩ := hK
  have hgs : IsIsometric (g.symm : P →+* P) := fun x => isIsometric_symm hg x
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  refine ⟨fun m => map (g.symm : P →+* P) (σ m), ⟨isIsometric_symm hg, AdmissibleSubstitutions.isAutomorphism_map _ hgs hσ,
    fun m => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [comp_map_symm_eq_map_symm_comp_map hg hσ (hβ m), ← hβτ m, comp_comp_eq_self_of_comp_eq_X hτ hσ hστ (hβ m)]
  · obtain ⟨τ', hτ', h⟩ := hlev i hi
    obtain ⟨σ', hσ', hτσ', -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ'
    refine ⟨fun m => map (g.symm : P →+* P) (σ' m), AdmissibleSubstitutions.isAutomorphism_map _ hgs hσ', fun m => ?_⟩
    obtain ⟨ρ, h0, h1, aτ, aσ, aτ'⟩ := exists_common_adm_of_three_isAut hτ hσ hτ'
    have hWg := coeffsNormLeOne_map_and_constantCoeff_map hg' (hW i)
    have hWs := coeffsNormLeOne_map_and_constantCoeff_map hgs (hW i)
    have hσ'B : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' m) := ⟨1, (hσ'.1 m).1⟩
    rw [comp_map_symm_eq_map_symm_comp_map hg hσ ⟨1, (hW i m).1⟩, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hWs l).2),
      ← AdmissibleSubstitutions.map_comp _ hgs (adm_of_coeffsNormLeOne_of_constantCoeff (hW i) h0) h0 h1 hσ'B]
    congr 1
    set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (g : P →+* P) (T.levelCoords p i l)) with hV
    have aV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ V := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp aσ (adm_of_coeffsNormLeOne_of_constantCoeff hWg h0) h0 h1.le
    have c1 : ∀ l, T.levelCoords p i l = Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (τ' l) := fun l => by
      rw [← comp_comp_eq_self_of_comp_eq_X hτ hσ hστ ⟨1, (hW i l).1⟩, h l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hWg l).2),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp aσ (adm_of_coeffsNormLeOne_of_constantCoeff hWg h0) h0 h1 ⟨1, (hτ'.1 l).1⟩]
    have c2 : T.levelCoords p i = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (τ' l) := funext c1
    conv_rhs => rw [c2]
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp aV aτ' h0 h1 hσ'B, hτσ', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  · intro a₀ a ha₀ ha hτa m
    show Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (g.symm : P →+* P) (a l)) (map (g.symm : P →+* P) (σ m)) = a₀ m
    rw [RecenteredComposition.evalAt_map (g.symm : P →+* P) hgs ha ⟨1, (hσ.1 m).1⟩]
    have e : a = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) := funext fun m => (hτa m).symm
    rw [e, ← evalAt_comp hτ (map_mem_openUnitDisc_of_isIsometric hg ha₀) ⟨1, (hσ.1 m).1⟩, hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    simp

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
