import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanAndDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem dominates_trans {S R' R : Subalgebra k K} (h1 : Dominates S R') (h2 : Dominates R' R) : Dominates S R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem idealIntegralClosure_normalizedBlowup_eq_of_idealNorm_eq (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupCalculus k) (hPt : ValuativePointProperties k) {W A : PointSpace k K} {I J : IdealSheaf k K} (hW : F.IsBlowupModel W) (hA : IsOpenSubspace A W)
    (hIi : IsCoherentIdeal A I) (hJi : IsCoherentIdeal A J) (hn : ∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) :
    (∀ R ∈ A, idealIntegralClosure R (I R) = idealIntegralClosure R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he; refine ⟨fun R hR => hR.elim, ?_⟩; ext R; simp [normalizedBlowup]
  obtain ⟨J0, hJ0, rfl⟩ := hW
  have Av := hV.openVar K A _ (isNormalVariety_normalizedBlowup_isModification hB hV hI hN hN2 hJ0).1 hA hne
  have key : ∀ {I J : IdealSheaf k K}, IsCoherentIdeal A I → IsCoherentIdeal A J → (∀ w ∈ F.tube A, idealNorm A I w ≤ idealNorm A J w) →
      ∀ R ∈ A, idealIntegralClosure R (I R) ⊆ idealIntegralClosure R (J R) := by
    intro I J hIi hJi hle R hR f hf
    obtain ⟨TI, tIf, tIs, ⟨a, ha, a0⟩, eI⟩ := exists_finite_generators (isOpenSubspace_self Av) hIi hR
    obtain ⟨TJ, tJf, tJs, ⟨b, hb, b0⟩, eJ⟩ := exists_finite_generators (isOpenSubspace_self Av) hJi hR
    have pt := isChartPoint_of_isNormalVariety Av hR
    rw [eI, (hIc.span (R := R) (I := TI)).2.1] at hf
    rw [eJ, (hIc.span (R := R) (I := TJ)).2.1]
    refine (hVT.test pt tJf ⟨b, hb, b0⟩).2 fun w wt c => ?_
    obtain ⟨g, hg, hgv⟩ := (hVT.test pt tIf ⟨a, ha, a0⟩).1 hf w wt c
    have tw : w ∈ F.tube A := ⟨by rw [wt]; exact hV.top F.var, by rw [wt]; exact one_mem_apply_top hV F.var F.idl, R, hR, c⟩
    have h1 := (hPt.norm Av hR c tIf ⟨a, ha⟩ tIs eI).2 g (by rw [eI]; exact subset_span hg)
    obtain ⟨⟨g', hg', e'⟩, -⟩ := hPt.norm Av hR c tJf ⟨b, hb⟩ tJs eJ
    exact ⟨g', hg', hgv.trans (h1.trans ((hle w tw).trans e'.le))⟩
  have ic : ∀ R ∈ A, idealIntegralClosure R (I R) = idealIntegralClosure R (J R) := fun R hR =>
    (key hIi hJi (fun w hw => (hn w hw).le) R hR).antisymm (key hJi hIi (fun w hw => (hn w hw).ge) R hR)
  exact ⟨ic, hN2.icl Av hIi hJi ic⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties
