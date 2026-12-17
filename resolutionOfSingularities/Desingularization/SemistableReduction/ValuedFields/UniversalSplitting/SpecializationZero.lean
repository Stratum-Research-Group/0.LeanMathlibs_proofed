import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.Specialization
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleAutomorphisms
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DisplacementComposition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem automorphism_rightInverse {χ : Fin j → series j Q} (hχ : autIdentityComponent χ) :
    ∃ G : Fin j → series j Q, IsAutomorphism G ∧ (∀ m, constantCoeff (G m) = 0) ∧ (∀ m, subst χ (G m) = X m) ∧
      ∀ m, subst G (χ m) = X m := by
  obtain ⟨G, hG, h1, h2⟩ := isAutomorphism_inv hχ.1
  have hG0 : ∀ m, constantCoeff (G m) = 0 := fun m => by
    have := FiberExtension.constantCoeff_comp_of_constantCoeff_eq_zero hχ.1 hχ.2 (f := G m) ⟨1, (hG.1 m).1⟩
    rw [h1] at this
    rw [← this]
    simp
  refine ⟨G, hG, hG0, fun m => ?_, fun m => ?_⟩
  · rw [← comp_eq_subst hχ.2]
    exact h1 m
  · rw [← comp_eq_subst hG0]
    exact h2 m

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y}

noncomputable def specializationZero (Z : InitialData W) (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  Z.taylorExpansion ⟨Z.κ (Y.T.u l), kappa_mem Z _⟩ - C (Z.κ (Y.T.u l))

lemma orthogonal_one (horth : Y.T.toReductionSetting.orthogonalComplement) (E : FieldExtensionData k P) (c : series (j + 1) E.Q) (hc : IsBounded c) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm c ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (fun i => map (E.i : P →+* E.Q) (Y.T.st i)) c :
      MvPowerSeries (Fin n ⊕ Fin 0) E.Q) := by
  have h := horth 1 (fun _ => 1) (fun _ => ⟨subset_closure (Subring.one_mem _), by simp⟩)
    (fun c' _ s => by rw [Fin.sum_univ_one, Subsingleton.elim s 0]; simp) E (fun _ => c)
    (fun _ => hc) 0
  simpa using h

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EliminationStandardForm
