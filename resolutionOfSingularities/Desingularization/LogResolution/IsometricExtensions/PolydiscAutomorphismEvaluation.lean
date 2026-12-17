import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerPoints
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma evalTsum_comp_of_isPolydiscAutomorphism {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint δ a) f := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ1 ρ2) δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left _ _)
  have hr' : ∀ m, ‖a m‖ ≤ max ρ1 ρ2 := fun m => (hr m).trans (le_max_right _ _)
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA' (le_max_of_le_left h10) (max_lt h11 h21) hr' hf

lemma inOpenUnitPolydisc_evalPoint {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalPoint δ a) := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ1 ρ2) δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left _ _)
  have hr' : ∀ m, ‖a m‖ ≤ max ρ1 ρ2 := fun m => (hr m).trans (le_max_right _ _)
  exact fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA' (le_max_of_le_left h10) (max_lt h11 h21).le hr' m).trans_lt
    (max_lt h11 h21)

theorem evalTsum_eq_iff_exists_evalPoint_eq {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m)) (hw0 : ∀ m, constantCoeff (w m) = 0)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) {D : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)}
    (hD : ∀ δ ∈ D, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m) {N : ℕ} (hN : D.encard = N)
    (hfib : ∀ z : Fin j → Q, {x | InOpenUnitPolydisc x ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (w m) = z m}.encard ≤ N)
    {a a' : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔ ∃ δ ∈ D, a' = evalPoint δ a := by
  constructor
  · intro h
    set F := {x : Fin j → Q | InOpenUnitPolydisc x ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)} with hF
    set O := (fun δ => evalPoint δ a) '' D with hO
    have hOF : O ⊆ F := by
      rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨inOpenUnitPolydisc_evalPoint (hD δ hδ).1 ha, fun m => ?_⟩
      rw [← evalTsum_comp_of_isPolydiscAutomorphism (hD δ hδ).1 ha (hwI m).hasBoundedCoeffs, (hD δ hδ).2 m]
    have hinj : Set.InjOn (fun δ => evalPoint δ a) D := fun δ hδ δ' hδ' he =>
      polydiscAutomorphism_eq_of_evalTsum_eq hwI hw0 hJ (hD δ hδ).1 (hD δ' hδ').1 (hD δ hδ).2 (hD δ' hδ').2 ha
        (fun m => congrFun he m)
    have hOenc : O.encard = N := by rw [hO, hinj.encard_image, hN]
    have hFle : F.encard ≤ N := hfib _
    have hOfin : O.Finite := Set.finite_of_encard_eq_coe hOenc
    have hFO : O = F := hOfin.eq_of_subset_of_encard_le hOF (by rw [hOenc]; exact hFle)
    have hmem : a' ∈ F := ⟨ha', fun m => (h m).symm⟩
    rw [← hFO] at hmem
    obtain ⟨δ, hδ, e⟩ := hmem
    exact ⟨δ, hδ, e.symm⟩
  · rintro ⟨δ, hδ, rfl⟩ m
    rw [← evalTsum_comp_of_isPolydiscAutomorphism (hD δ hδ).1 ha (hwI m).hasBoundedCoeffs, (hD δ hδ).2 m]

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate
