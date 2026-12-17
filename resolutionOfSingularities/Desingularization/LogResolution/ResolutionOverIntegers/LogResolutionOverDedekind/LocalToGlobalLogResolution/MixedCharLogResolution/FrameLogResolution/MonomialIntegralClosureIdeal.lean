import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosureBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isMonomialAt_integralClosureIdeal (hB : ChartAxioms k) (hI : IntegralClosureProperties k) (hTM : ChartMonomialExpansionProperties k) {p : ℕ} (hp : p.Prime) (hpu : ¬ IsUnit (p : k))
    {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {J : IdealSheaf k K} {R : Subalgebra k K}
    (hG : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsGoodBoundaryPoint p π D R) (hsub : spanIn R (J R) = J R) (hJm : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π D J R) (hcos : π R ⊆ radicalIn R (J R)) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π D (integralClosureIdeal J) R := by
  replace hJm : J R = spanIn R (J R ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R) := hJm
  show idealIntegralClosure R (J R) = spanIn R (idealIntegralClosure R (J R) ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R)
  have hJR : J R ⊆ R := by
    intro x hx; rw [hJm] at hx; exact IntegralClosureExponents.spanIn_subset_of_subset (by intro y hy; exact hy.2.1) hx
  have hJi : J R ⊆ idealIntegralClosure R (J R) := fun x hx => hI.span.2.2.1 (Submodule.subset_span hx)
  have hπR : π R ⊆ R := fun x hx => (hcos hx).1
  have hbR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ R := boundaryIdealWithDivisors_subset hπR
  rcases hG with ⟨hpt, ⟨h1, -⟩ | ⟨A, r, Q, e, α, β, hch, hRA, ⟨T⟩, hBd, hα⟩⟩
  · have h1J : (1 : K) ∈ J R := by
      obtain ⟨-, n, hn⟩ := hcos h1; rw [one_pow, hsub] at hn; exact hn
    have hnorm := (hB.pt hpt).2.1
    refine idealIntegralClosure_eq_spanIn_inter_boundaryMonoid hI (T := {1}) ?_ ?_ ?_
    · apply Set.Subset.antisymm
      · intro f hf; exact mem_spanIn_one ((hI.sub hnorm hJR hf).1)
      · intro f hf
        rw [← hI.span.1]
        exact spanIn_subset_spanIn_of_subset (fun y hy => by rw [hy]; exact Submodule.subset_span (hJi h1J)) hf
    · rintro y rfl; exact hJi h1J
    · rintro y rfl
      exact ⟨R.one_mem, one_ne_zero, fun x hx => ⟨hbR hx, 1, by rw [pow_one]; exact mem_spanIn_one (hbR hx)⟩⟩
  · obtain ⟨-, -, hc, -, -, -, -⟩ := hTM K A p Q e α β hp hpu T R hRA hα
    have hAR : A ≤ R := by
      obtain ⟨P, -, rfl⟩ := hRA
      intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
    have hQR : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => hAR (T.emem a ha)
    have hβQ : β ∈ Q := T.βint.1
    obtain ⟨-, hradA⟩ := hBd R hRA
    have hE : IsMonoidIdeal Q {q | q ∈ Q ∧ unitMonomial e q ∈ J R} :=
      ⟨fun q hq => hq.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, by
        rw [IntegralClosureExponents.unitMonomial_add, mul_comm]; exact mul_mem_of_spanIn_eq hsub (hQR b hb) ha.2⟩⟩
    have hJE : J R = monomialSpanOfSet R e {q | q ∈ Q ∧ unitMonomial e q ∈ J R} := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [hJm] at hx
        unfold monomialSpanOfSet
        refine spanIn_subset_spanIn_of_subset ?_ hx
        rintro y ⟨hyJ, hyR, hy0, hym⟩
        obtain ⟨n, hn⟩ := exists_pow_div_mem_of_radicalIn_eq hy0 hym (hQR β hβQ) hradA
        obtain ⟨q, hq, u, hu, rfl⟩ := hc y hyR hy0 ⟨n, by rw [IntegralClosureExponents.unitMonomial_nsmul]; exact hn⟩
        have hqJ : unitMonomial e q ∈ J R := by
          have := mul_mem_of_spanIn_eq hsub hu.2.2 hyJ
          rwa [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at this
        exact mul_mem_of_spanIn_eq (spanIn_spanIn R _) hu.1 (Submodule.subset_span ⟨q, ⟨hq, hqJ⟩, rfl⟩)
      · unfold monomialSpanOfSet
        intro x hx
        rw [← hsub]
        exact spanIn_subset_spanIn_of_subset (fun y hy => by
          obtain ⟨q, hq, rfl⟩ := hy; exact Submodule.subset_span hq.2) hx
    have hic := integralClosureMonomialIdealOnChart_of_chartMonomialExpansion k hB hI hTM K A p Q e α β hp hpu T hch R hRA hα _ hE
    rw [← hJE] at hic
    unfold monomialSpanOfSet at hic
    refine idealIntegralClosure_eq_spanIn_inter_boundaryMonoid hI hic ?_ ?_
    · rintro y ⟨q, hq, rfl⟩; rw [hic]; exact Submodule.subset_span ⟨q, hq, rfl⟩
    · rintro y ⟨q, hq, rfl⟩
      refine ⟨hQR q hq.1, IntegralClosureExponents.unitMonomial_ne_zero e q, fun x hx => ?_⟩
      have hxb : x ∈ radicalIn R {unitMonomial e β} := by
        rw [← hradA]; exact ToricLogChart.LogChartCombinatorics.mem_radicalIn_self (hbR hx) hx
      obtain ⟨n, hn⟩ := T.βint.2 q hq.1
      refine mem_radicalIn_singleton_trans hxb ⟨hQR β hβQ, n, ?_⟩
      have h2 : unitMonomial e β ^ n = unitMonomial e (n • β - q) * unitMonomial e q := by
        rw [← IntegralClosureExponents.unitMonomial_add, sub_add_cancel, IntegralClosureExponents.unitMonomial_nsmul]
      rw [h2]; exact mul_mem_of_spanIn_eq (spanIn_spanIn R _) (hQR _ hn) (Submodule.subset_span rfl)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure
