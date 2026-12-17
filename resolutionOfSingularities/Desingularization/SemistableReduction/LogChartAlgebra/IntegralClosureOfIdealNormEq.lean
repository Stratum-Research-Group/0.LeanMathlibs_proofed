import Desingularization.SemistableReduction.LogChartAlgebra.ModelNormalizedBlowupComposition
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem integralClosure_eq_of_idealNorm_eq (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) {W A : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : F.IsNormalizedBlowupModel W) (hA : Desingularization.LogRegularModels.IsOpenSubspace A W)
    (hIi : Desingularization.LogRegularModels.IsCoherentIdeal A I) (hJi : Desingularization.LogRegularModels.IsCoherentIdeal A J) (hn : ∀ w ∈ F.tube A, Desingularization.LogRegularModels.idealNorm A I w = Desingularization.LogRegularModels.idealNorm A J w) :
    (∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧ Desingularization.LogRegularModels.normalizedBlowup A I = Desingularization.LogRegularModels.normalizedBlowup A J := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he
    refine ⟨fun R hR => hR.elim, ?_⟩
    ext R
    simp [Desingularization.LogRegularModels.normalizedBlowup]
  obtain ⟨J0, hJ0, rfl⟩ := hW
  have Av := hV.openVar K A _ (isNormalVariety_normalizedBlowup_variety hB hV hI hN hN2 hJ0).1 hA hne
  have key : ∀ {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsCoherentIdeal A I → Desingularization.LogRegularModels.IsCoherentIdeal A J → (∀ w ∈ F.tube A, Desingularization.LogRegularModels.idealNorm A I w ≤ Desingularization.LogRegularModels.idealNorm A J w) →
      ∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J R) := by
    intro I J hIi hJi hle R hR f hf
    obtain ⟨TI, tIf, tIs, ⟨a, ha, a0⟩, eI⟩ := exists_finite_spanIn_eq (isOpenSubspace_self Av) hIi hR
    obtain ⟨TJ, tJf, tJs, ⟨b, hb, b0⟩, eJ⟩ := exists_finite_spanIn_eq (isOpenSubspace_self Av) hJi hR
    have pt := isPoint_of_mem_variety Av hR
    rw [eI, (hIc.span (R := R) (I := TI)).2.1] at hf
    rw [eJ, (hIc.span (R := R) (I := TJ)).2.1]
    refine (hVT.test pt tJf ⟨b, hb, b0⟩).2 fun w wt c => ?_
    obtain ⟨g, hg, hgv⟩ := (hVT.test pt tIf ⟨a, ha, a0⟩).1 hf w wt c
    have tw : w ∈ F.tube A :=
      ⟨by rw [wt]; exact hV.top F.var, by rw [wt]; exact one_mem_apply_top hV F.var F.idl, R, hR, c⟩
    have h1 := (hPt.norm Av hR c tIf ⟨a, ha⟩ tIs eI).2 g (by rw [eI]; exact subset_span hg)
    obtain ⟨⟨g', hg', e'⟩, -⟩ := hPt.norm Av hR c tJf ⟨b, hb⟩ tJs eJ
    exact ⟨g', hg', hgv.trans (h1.trans ((hle w tw).trans e'.le))⟩
  have ic : ∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R) := fun R hR =>
    (key hIi hJi (fun w hw => (hn w hw).le) R hR).antisymm
      (key hJi hIi (fun w hw => (hn w hw).ge) R hR)
  exact ⟨ic, hN2.icl Av hIi hJi ic⟩

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
