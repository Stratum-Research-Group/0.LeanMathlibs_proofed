import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.ChartMonomials
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.OddWeightGenerator
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorOutsidePrime
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.oddIdeal_locally_principal_of_generator_notMem (hc : c ≠ 0) (hs : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgt : (⟨_, hs⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R)
    (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)) [hP : P.IsPrime]
    (hgP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∉ P) :
    ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n),
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n)).map (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) z} := by
  let ι : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n := (Subalgebra.inclusion _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart).toRingHom
  have hnot : ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ P.comap ι := fun h => hgP (h hgt)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal, Ideal.span_le] at hnot
  obtain ⟨x, ⟨f, hf, h, hh, hx⟩, hxP⟩ := Set.not_subset.1 hnot
  have hxP' : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart x.2⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ∉ P := hxP
  refine ⟨⟨f, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart f.2⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_mono _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hf, le_antisymm ?_ ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨f', hf', rfl⟩
    rw [SetLike.mem_coe]
    obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.exists_forall_ge_mul_pow_mem hc hs f'.2
    have ha : (f' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single n c ^ (2 * N) ∈ R := hN _ (by omega)
    have hao : (⟨_, ha⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddAt_mul_even_pow hf' N
    have hha := hh _ hao
    have hsP : (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ^ (2 * N) * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart x.2⟩ ∉ P := fun hm =>
      (hP.mem_or_mem hm).elim (fun h1 => hgP (hP.mem_of_pow_mem _ h1)) hxP'
    have hu : IsUnit (algebraMap _ (Localization.AtPrime P)
        ((⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ^ (2 * N) * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart x.2⟩)) :=
      IsLocalization.map_units (M := P.primeCompl) _ ⟨_, hsP⟩
    have e : f' * ((⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hs⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R c n) ^ (2 * N) * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart x.2⟩) =
        ⟨f, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart f.2⟩ * ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hha⟩ := Subtype.ext (by
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rw [hx]; ring)
    rw [← Ideal.mul_unit_mem_iff_mem _ hu, ← map_mul, e, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddElements_mono _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.le_traceBlowupChart hf))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupChart.GeneratorOutsidePrime
