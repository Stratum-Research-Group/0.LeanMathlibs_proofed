import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.TraceGeneratorIdeals
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SquareNormList
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_traceSquareList : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D hD hI
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hI.1
  have : IsNoetherianRing R := hI.2.1
  have hwt := hI.2.2.2.2.2.2.2.2.2.2.1
  have hτI := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ : ∀ D ∈ Dset, (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R :=
    fun D hD => ⟨(hτI D hD).2.1, (hτI D hD).2.2.1⟩
  have hτ0 : ∀ D ∈ Dset, τ D ≠ 0 := fun D hD => (hτI D hD).1
  have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_list_absorbing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal_mono R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R)
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_list_absorbing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal_mono R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R)
  refine h1.elim fun L1 hL1 => h2.elim fun L2 hL2 => ?_
  have huR : (single (Pi.single D (1 : ℤ)) (1 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := (hτI D hD).2.2.2
  have hp0 : ((1 : K), (Pi.single D (1 : ℤ) : Fin r → ℤ)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R := by
    refine ⟨one_ne_zero, huR, ?_⟩
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal
    refine Ideal.subset_span ⟨⟨_, huR⟩, ⟨Pi.single D 1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _, ?_⟩, 1,
      fun g _ => by rw [one_mul]; exact g.2, by rw [mul_one]⟩
    rw [Pi.single_eq_same]
    exact odd_one
  let F : List (K × (Fin r → ℤ)) := ((1 : K), (Pi.single D (1 : ℤ) : Fin r → ℤ)) :: (L1 ++ L2)
  have hsub1 : ∀ p ∈ L1, p ∈ F := fun p hp => List.mem_cons_of_mem _ (List.mem_append_left _ hp)
  have hsub2 : ∀ p ∈ L2, p ∈ F := fun p hp => List.mem_cons_of_mem _ (List.mem_append_right _ hp)
  have hFmon : ∀ p ∈ F, p ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; exact hp0
    · rcases List.mem_append.mp h with h' | h'
      · exact hL1.1 p h'
      · exact hL2.1 p h'
  refine ⟨F, List.cons_ne_nil _ _, fun p hp => hFmon p hp, ?_, ?_⟩
  · intro x hx
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_sum_of_mem_monomialsIdeal R F x (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal_mono R L1 F hsub1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceIdeal_le_monomialsIdeal D hR L1 hL1.2 hx))
  · intro c m h hJ
    by_cases hc : c = 0
    · have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m = 0 := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
        rw [hc, zero_pow two_ne_zero, zero_mul, single_zero]
      rw [h0]
      exact Submodule.zero_mem _
    · have hp : (c, m) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R := ⟨hc, h, hJ⟩
      have hsq : (⟨single m c ^ 2, R.pow_mem h 2⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R F :=
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal_mono R L2 F hsub2 (hL2.2 _ hp (Ideal.subset_span ⟨(c, m), List.mem_singleton_self _, rfl⟩))
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squareNorm_mem_span_squareNorms hR hwt hτ0 hτ F (fun p hp => ⟨(hFmon p hp).1, (hFmon p hp).2.fst⟩) c m hc h hsq

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SquareNormList
