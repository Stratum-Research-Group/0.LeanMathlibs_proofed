import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.DivisorRadical
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.ParameterPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.TwoDirections
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.UniqueOddParameter
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ParityAdaptedParameters
universe u

section

open AddMonoidAlgebra IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_parityAdapted_regularParameters : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariantHasAdaptedParameters.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG hI P _ hP
  have hR := hI.1
  have hN := hI.2.1
  have hG := hI.2.2.1
  have hc := hI.2.2.2.2.2.2.2.1
  have hπ := hI.2.2.2.2.2.2.2.2.1
  have hZ := hI.2.2.2.2.2.2.2.2.2.1
  have hNew := hI.2.2.2.2.2.2.2.2.2.2.2.1
  have hU := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRoot := hI.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hu : ∀ E ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E ∈ R := fun E hE => (hU E hE).2.2.2
  have hGP := hG P hP
  haveI hreg := hGP.1
  obtain ⟨d, y, hy, hrsp, σ0, hσ0, hzgen, hdgen⟩ := hGP.2
  have hM : ∀ D : {D : Dset // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1 R cπ nπ ≤ P}, ∃ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D.1.1 (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧
      (∀ b, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D.1.1 (y b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → b = j) ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1.1 R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} ∧
      (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P)) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D.1.1 R cπ nπ).minimalPrimes ∧
      (⟨_, hπ⟩ : R) ∉
        (Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}).comap (algebraMap R (Localization.AtPrime P)) :=
    fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.exists_unique_odd_parameter_generating_divisorIdeal hR hN hc hπ hu hRoot P hP hy hrsp D.1.2 D.2
  choose j hjodd hjuniq hjmap hjmin hjπ using hM
  have hne : ∀ x D, σ0 x ≠ j D := by
    intro x D hxD
    have hQhom := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.comap_span_parameter_homogeneous hR P hy hrsp (j D)
    haveI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.span_parameter_isPrime hrsp (j D)
    haveI hQp : ((Ideal.span {algebraMap R (Localization.AtPrime P) (y (j D))}).comap
        (algebraMap R (Localization.AtPrime P))).IsPrime := Ideal.comap_isPrime _ _
    cases x with
    | inl i =>
      have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i.1) ≤ (Ideal.span {algebraMap R (Localization.AtPrime P) (y (j D))}).comap
          (algebraMap R (Localization.AtPrime P)) := by
        intro z hz
        rw [Ideal.mem_comap, ← hxD, ← hzgen i]
        exact Ideal.mem_map_of_mem _ hz
      exact hjπ D ((hZ ((Ideal.span {algebraMap R (Localization.AtPrime P) (y (j D))}).comap
        (algebraMap R (Localization.AtPrime P))) hQhom).mpr ⟨i.1, hle⟩ hπ)
    | inr D0 =>
      have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D0.1) ≤ (Ideal.span {algebraMap R (Localization.AtPrime P) (y (j D))}).comap
          (algebraMap R (Localization.AtPrime P)) := by
        intro z hz
        rw [Ideal.mem_comap, ← hxD, ← hdgen D0]
        exact Ideal.mem_map_of_mem _ hz
      exact hNew D.1.1 D.1.2 D0.1 D0.2.1 _ (hjmin D) hle
  have hjinj : ∀ D D', j D = j D' → D = D' := by
    intro D D' hjj
    by_contra hDD
    have hne' : D'.1.1 ≠ D.1.1 := fun h => hDD (Subtype.ext (Subtype.ext h.symm))
    have ho' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D'.1.1 (y (j D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by rw [hjj]; exact hjodd D'
    have huQ' : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D'.1.1, hu D'.1.1 D'.1.2⟩ : R) ∈
        (Ideal.span {algebraMap R (Localization.AtPrime P) (y (j D))}).comap
          (algebraMap R (Localization.AtPrime P)) := by
      rw [hjj]; exact (hjmin D').1.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_mem_divisorIdeal D'.1.1 _)
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.false_of_parameter_odd_in_two_directions hc hπ hu hRoot P hrsp D.1.2 D'.1.2 hne' (hjodd D) ho'
      ((hjmin D).1.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ParityParameters.coordinate_mem_divisorIdeal D.1.1 _)) huQ' (hjπ D)
  have hinj : Function.Injective (Sum.elim σ0 j) := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl x' => exact congrArg Sum.inl (hσ0 hab)
      | inr D' => exact absurd hab (hne x D')
    | inr D =>
      cases b with
      | inl x' => exact absurd hab.symm (hne x' D)
      | inr D' => exact congrArg Sum.inr (hjinj D D' hab)
  refine ⟨d, y, hy, hrsp, Sum.elim σ0 j, hinj, fun i => hzgen i, fun D => hdgen D,
    fun D => ⟨hjodd D, fun D' hD' => ?_, hjmap D⟩, fun x D => ?_⟩
  · obtain ⟨n, hn⟩ := hy (j D)
    by_cases he : Even (n D'.1.1)
    · exact ⟨n, hn, he⟩
    · exact absurd (hjinj D D' (hjuniq D' (j D) ⟨n, hn, Int.not_even_iff_odd.mp he⟩)).symm hD'
  · obtain ⟨n, hn⟩ := hy (σ0 x)
    by_cases he : Even (n D.1.1)
    · exact ⟨n, hn, he⟩
    · exact absurd (hjuniq D (σ0 x) ⟨n, hn, Int.not_even_iff_odd.mp he⟩) (hne x D)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ParityAdaptedParameters
