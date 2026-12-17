import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.LocalDivisibility
import Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.EvenWeightElements
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.single_ne_zero {m : Fin r → ℤ} {a : K} (ha : a ≠ 0) : (single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff m) h
  simpa [AddMonoidAlgebra.coeff_single] using this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isHomogeneousIdeal_oddIdeal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R) := by
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_span hR
  rintro t ⟨mt, hmt, hodd⟩ m hm
  by_cases h : m = mt
  · have e : (⟨_, hm⟩ : R) = t := Subtype.ext (by
      show single m ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) = t
      rw [h]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hmt).symm)
    rw [e]; exact Ideal.subset_span ⟨mt, hmt, hodd⟩
  · have e : (⟨_, hm⟩ : R) = 0 := Subtype.ext (by
      show single m ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) = 0
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coeff_eq_zero_of_homogeneous hmt h, single_zero])
    rw [e]; exact Ideal.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.oddIdeal_le_comap_inclusion : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)).comap
    (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart (D := D) (R := R) (c := c) (n := n))).toRingHom := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.span_le]
  intro z hz
  exact Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_mono _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hz)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_even_weight_notMem_mul_mem_oddIdeal (hL : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocallyEqualsOddIdeal.{u}) {s0 : ℕ} {zG : Fin s0 → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {τ : Fin r → K}
    {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hc : c ≠ 0)
    (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) [hP : P.IsPrime]
    (hPh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) P) (hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∈ P)
    {t : R} (ht : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) {wt : Fin r → ℤ} (hwt : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) wt) :
    ∃ (s' : R) (q : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q ∧ Even (q D) ∧
      (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart s'.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∉ P ∧ s' * t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := by
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hI.1
  let ι : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n := (Subalgebra.inclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart).toRingHom
  let p : Ideal R := P.comap ι
  have hpP : p.IsPrime := Ideal.comap_isPrime ι P
  have hph : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R p := fun f hf m h => hPh (ι f) hf m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart h)
  have htr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ p := by
    intro x hx
    show ι x ∈ P
    have e : ι x = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.mul_monomialInverse_mem (c := c) (n := n) hx⟩ := Subtype.ext (by
      show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single n c * ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n)
      rw [mul_comm (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), ← mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_mul])
    rw [e]; exact P.mul_mem_right _ hgP
  have hG := (hI.2.2.1 p hph).2
  obtain ⟨d, y, hyh, hrsp, -⟩ := hG
  have hloc := hL k K r D R hR hI.2.1 p hph d y hyh hrsp htr
  have hmem : algebraMap R (Localization.AtPrime p) t ∈
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime p)) := by
    rw [← hloc]; exact Ideal.mem_map_of_mem _ ht
  obtain ⟨s, hsp, hst⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff p _ t).1 hmem
  obtain ⟨s', q, hq, hs'p, hs't⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_homogeneous_notMem_mul_mem_of_mul_mem hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.isHomogeneousIdeal_oddIdeal hR) hwt hsp hst
  refine ⟨s', q, hq, ?_, hs'p, hs't⟩
  by_contra hne
  exact hs'p (htr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_le_traceIdeal D R (Ideal.subset_span ⟨q, hq, Int.not_even_iff_odd.1 hne⟩)))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.EvenWeightElements
