import Foliation.Curves.GlobalStep.PrincipalSpanLemmas

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem dominates_trans {S R' R : Subalgebra k K} (h1 : Dominates S R') (h2 : Dominates R' R) : Dominates S R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem integralClosure_eq_and_normalizedBlowup_eq_of_idealNorm_eq (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k) {W A : Model k K} {I J : IdealSheaf k K} (hW : F.IsModel W) (hA : IsOpenSubspace A W)
    (hIi : IsCoherentIdeal A I) (hJi : IsCoherentIdeal A J) (hn : ∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) :
    (∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he; refine ⟨fun R hR => hR.elim, ?_⟩; ext R; simp [normalizedBlowup]
  obtain ⟨J0, hJ0, rfl⟩ := hW
  have Av := hV.openVar K A _ (nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ0).1 hA hne
  have key : ∀ {I J : IdealSheaf k K}, IsCoherentIdeal A I → IsCoherentIdeal A J → (∀ w ∈ F.tube A, idealNorm A I w ≤ idealNorm A J w) →
      ∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J R) := by
    intro I J hIi hJi hle R hR f hf
    obtain ⟨TI, tIf, tIs, ⟨a, ha, a0⟩, eI⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' Av) hIi hR
    obtain ⟨TJ, tJf, tJs, ⟨b, hb, b0⟩, eJ⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' Av) hJi hR
    have pt := isPoint_of_mem_isVariety Av hR
    rw [eI, (hIc.span (R := R) (I := TI)).2.1] at hf
    rw [eJ, (hIc.span (R := R) (I := TJ)).2.1]
    refine (hVT.test pt tJf ⟨b, hb, b0⟩).2 fun w wt c => ?_
    obtain ⟨g, hg, hgv⟩ := (hVT.test pt tIf ⟨a, ha, a0⟩).1 hf w wt c
    have tw : w ∈ F.tube A := ⟨by rw [wt]; exact hV.top F.isVariety, by rw [wt]; exact one_mem_isCoherentIdeal_top hV F.isVariety F.isCoherentIdeal_boundaryIdeal, R, hR, c⟩
    have h1 := (hPt.norm Av hR c tIf ⟨a, ha⟩ tIs eI).2 g (by rw [eI]; exact subset_span hg)
    obtain ⟨⟨g', hg', e'⟩, -⟩ := hPt.norm Av hR c tJf ⟨b, hb⟩ tJs eJ
    exact ⟨g', hg', hgv.trans (h1.trans ((hle w tw).trans e'.le))⟩
  have ic : ∀ R ∈ A, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R) := fun R hR =>
    (key hIi hJi (fun w hw => (hn w hw).le) R hR).antisymm (key hJi hIi (fun w hw => (hn w hw).ge) R hR)
  exact ⟨ic, hN2.icl Av hIi hJi ic⟩

end Foliation.Curves.GlobalStep
