import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.KrullDimension
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.height_map_quotient_extension_eq_zero (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {P : Ideal R} [hPp : P.IsPrime]
    (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) :
    letI : Algebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) R := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom.toAlgebra
    (P.map (Ideal.Quotient.mk (P0.map (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) R)))).height = 0 := by
  letI : Algebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) R := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom.toAlgebra
  set I := P0.map (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) R) with hIdef
  have hI : I = P0.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := rfl
  have hIP : I ≤ P := by
    rw [hI, Ideal.map_le_iff_le_comap, hc]
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by
    rw [Ideal.mk_ker]
    exact hIP
  haveI hPb : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨hPb, bot_le⟩, fun q hq hle => ?_⟩
  haveI : q.IsPrime := hq.1
  set Q := q.comap (Ideal.Quotient.mk I)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : P0.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) ≤ Q := by
    rw [← hI]
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact q.zero_mem
  have hPQ : P ≤ Q := by
    intro x hx
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR x]
    exact Ideal.sum_mem _ fun n _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mem_of_map_comap_le ht hc hIQ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n _) (hP x hx n _)
  exact Ideal.map_le_iff_le_comap.2 hPQ

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ringKrullDim_localization_le (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) [hN : IsNoetherianRing R] {P : Ideal R}
    [hPp : P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} [P0.IsPrime]
    (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) :
    ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim (Localization.AtPrime P0) := by
  letI : Algebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) R := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom.toAlgebra
  haveI : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_isNoetherianRing hR hN
  haveI : P.LiesOver P0 := ⟨by rw [Ideal.under_def]; exact hc.symm⟩
  have h := Ideal.height_le_height_add_of_liesOver P0 P
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.height_map_quotient_extension_eq_zero hR ht hP hc, add_zero] at h
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,
    IsLocalization.AtPrime.ringKrullDim_eq_height P0]
  exact_mod_cast h

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.KrullDimension
