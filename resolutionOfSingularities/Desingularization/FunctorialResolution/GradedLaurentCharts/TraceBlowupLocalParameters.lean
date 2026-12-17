import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateSystem
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.ExceptionalCoordinates
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddIndices
import Desingularization.FunctorialResolution.GradedLaurentCharts.UnitSummand
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupLocalParameters
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ}
variable (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime]

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_regular_parameters (hc : c ≠ 0) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) [IsNoetherianRing R]
    [IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)] {d : ℕ} (y : Fin d → R)
    (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n)))) y)
    (hOJ : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → y j ∈ J)
    (hJ : J.map (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n)))))) =
      Ideal.span ((fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))))) (y j)) ''
        {j | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}))
    (hgJ : (⟨single n c, hzR⟩ : R) ∈ J) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧ ∃ (p : ℕ) (w : Fin p → Localization.AtPrime Q)
      (ι : {j : Option (Fin d) // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) j ∈ maximalIdeal (Localization.AtPrime Q)} → Fin p),
      Ideal.span (Set.range w) = maximalIdeal _ ∧ ringKrullDim (Localization.AtPrime Q) = p ∧
        Function.Injective ι ∧ ∀ j, w (ι j) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (fun j => algebraMap R _ (y j)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
          (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩)
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) j.1 := by
  classical
  have hOeq : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y : Finset (Fin d)) : Set (Fin d)) = {j | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} := by
    ext j; simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices]
  have hzh := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_single_ne_zero Q hc hzR
  have ht : ∀ j ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (algebraMap R _ (y j)) =
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ j := by
    intro j hj
    have hj' := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices y j).mp hj
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter_of_odd Q y hOJ hj']
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_of_mem Q hc hzR (hOJ j hj')
  have hexp : ∀ x : R, x ∈ J → ∃ (tt : Finset (Fin d)) (_ : ∀ j ∈ tt, j ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y)
      (g : tt → Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))))),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (algebraMap R _ x) = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q)
        ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ * ∑ j : tt, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (g j) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ j := by
    intro x hx
    have hxI : algebraMap R (Localization.AtPrime (Ideal.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))) Q)) x ∈
        J.map (algebraMap R (Localization.AtPrime (Ideal.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))) Q))) :=
      Ideal.mem_map_of_mem _ hx
    rw [hJ] at hxI
    obtain ⟨tt, htt, g, hg⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp hxI
    refine ⟨tt, fun j hj => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices y j).mpr (htt hj), g, ?_⟩
    rw [← hg, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_eq_mul, map_mul, ht j ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_oddIndices y j).mpr (htt j.2))]; ring
  obtain ⟨tt, htt, g0, hg0⟩ := hexp _ hgJ
  have hg0' : ∑ j : tt, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (g0 j) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ j = 1 := by
    apply mul_left_cancel₀ hzh
    rw [← hg0, mul_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap]; rfl
  obtain ⟨i₀, -, hi₀⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_isUnit_of_sum_eq_one _ _ hg0'
  have hu := isUnit_of_mul_isUnit_right hi₀
  have hgenS : ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n, algebraMap _ (Localization.AtPrime Q) x ∈
      Subring.closure (Set.range (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y : Set (Fin d))) := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨f, hf, rfl⟩
      · apply Subring.subset_closure; left
        exact ⟨algebraMap R _ ⟨x, hx⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap _ Q _⟩
      · obtain ⟨tt, htt, g, hg⟩ := hexp f hf
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_of_mem Q hc hzR hf] at hg
        have hsum := mul_left_cancel₀ hzh hg
        rw [hsum]
        refine Subring.sum_mem _ (fun j _ => Subring.mul_mem _ ?_ ?_)
        · exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
        · exact Subring.subset_closure (Or.inr ⟨j, htt j j.2, rfl⟩)
    | algebraMap a =>
      apply Subring.subset_closure; left
      exact ⟨algebraMap R _ (algebraMap k R a), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap _ Q _⟩
    | add x y _ _ hx hy =>
      have e : (⟨x + y, Subalgebra.add_mem _ ‹_› ‹_›⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) = ⟨x, ‹_›⟩ + ⟨y, ‹_›⟩ := rfl
      rw [e, map_add]; exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have e : (⟨x * y, Subalgebra.mul_mem _ ‹_› ‹_›⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) = ⟨x, ‹_›⟩ * ⟨y, ‹_›⟩ := rfl
      rw [e, map_mul]; exact Subring.mul_mem _ hx hy
  have hS : ∀ w : Localization.AtPrime Q,
      ∃ a ∈ Subring.closure (Set.range (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y : Set (Fin d))),
      ∃ b ∈ Subring.closure (Set.range (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y : Set (Fin d))),
        IsUnit b ∧ w * b = a := by
    intro w
    obtain ⟨⟨c0, s0⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl w
    exact ⟨_, hgenS c0, _, hgenS s0, IsLocalization.map_units _ s0, IsLocalization.mk'_spec _ c0 s0⟩
  have hzI : algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))))) ⟨single n c, hzR⟩ ∈
      Ideal.span ((fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))))) (y j)) ''
        ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y : Finset (Fin d)) : Set (Fin d))) := by
    rw [hOeq, ← hJ]; exact Ideal.mem_map_of_mem _ hgJ
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.replacedParameters_span_maximalIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_injective _ Q) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.comap_chartLocalizationMap_maximalIdeal _ Q) (fun j => algebraMap R _ (y j))
    hrsp.1 hrsp.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIndices D y) _ hzh ⟨_, hzI, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap _ Q _⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ) ht i₀
    (htt i₀ i₀.2) hu hS

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupLocalParameters
