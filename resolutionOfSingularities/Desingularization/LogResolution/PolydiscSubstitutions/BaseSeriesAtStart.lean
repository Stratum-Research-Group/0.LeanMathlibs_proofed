import Desingularization.LogResolution.PolydiscSubstitutions.ExtendedCoordChange
import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismAdmissible
import Desingularization.LogResolution.IsometricExtensions.FreeAutGroupOfFinite
import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem exists_isPolydiscAutomorphism_inverse_of_isAutFixingOrigin {χ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hχ : IsAutFixingOrigin χ) :
    ∃ G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism G ∧ (∀ m, constantCoeff (G m) = 0) ∧ (∀ m, subst χ (G m) = X m) ∧
      ∀ m, subst G (χ m) = X m := by
  obtain ⟨G, hG, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hχ.1
  have hG0 : ∀ m, constantCoeff (G m) = 0 := by
    intro m
    have hc := DeckSetTranslation.constantCoeff_comp_of_constantCoeff_eq_zero hχ.1 hχ.2 (f := G m) ⟨1, (hG.1 m).1⟩
    rw [h1] at hc
    rw [← hc]
    simp
  refine ⟨G, hG, hG0, ?_, ?_⟩
  · intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hχ.2]
    exact h1 m
  · intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG0]
    exact h2 m

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

noncomputable def baseSeriesAtStart (Z : FlowStartData W) (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  Z.taylor ⟨Z.κ (Y.T.u l), coeffFieldEmbedding_mem_ambientField Z _⟩ - C (Z.κ (Y.T.u l))

lemma supNorm_le_supNorm_subst_baseSeries_of_orthonormal (horth : Y.T.toUltrametricSetting.OrthonormalOverUnitBall) (E : BigIsometricExtension k P) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (fun i => map (E.i : P →+* E.Q) (Y.T.st i)) c :
      MvPowerSeries (Fin n ⊕ Fin 0) E.Q) := by
  have h := horth 1 (fun _ => 1) (fun _ => ⟨subset_closure (Subring.one_mem _), by simp⟩)
    (fun c' _ s => by rw [Fin.sum_univ_one, Subsingleton.elim s 0]; simp) E (fun _ => c)
    (fun _ => hc) 0
  simpa using h

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
