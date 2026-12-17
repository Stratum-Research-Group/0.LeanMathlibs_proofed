import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddChartContainment
import Desingularization.FunctorialResolution.GradedLaurentCharts.RegularParameterQuotients
import Desingularization.FunctorialResolution.GradedLaurentCharts.TwoOddParameters
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddParameterGenerates
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_not_le_of_odd_parameter_generates {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} [hRn : IsNoetherianRing R] (P : Ideal R) [P.IsPrime]
    {d : ℕ} (y : Fin d → R) (hyh : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) {j : Fin d}
    (hj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hsing : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) (y j)}) : ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ P := by
  classical
  intro htr
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG)
  have hts : (t : Set R) ⊆ Submodule.span R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) := fun x hx =>
    (ht ▸ Submodule.subset_span hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R)
  obtain ⟨F, hFs, hFt⟩ := Submodule.subset_span_finite_of_subset_span hts
  have hspan : Submodule.span R (F : Set R) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (hFs.trans Submodule.subset_span)
    · rw [← ht]; exact Submodule.span_le.mpr hFt
  have hloc : ∀ f ∈ F, ∃ (b : R) (s : P.primeCompl), (s : R) * f = y j * b := by
    intro f hf
    have hfI : algebraMap R (Localization.AtPrime P) f ∈
        Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} := by
      rw [← hsing]; exact Ideal.mem_map_of_mem _ (hspan ▸ Submodule.subset_span hf)
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hfI
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
    refine ⟨b, s, IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors ?_⟩
    rw [map_mul, map_mul, ← ha, ← mul_assoc, mul_comm _ (IsLocalization.mk' _ b s),
      IsLocalization.mk'_spec, mul_comm]
  choose! bF sF hbs using hloc
  set s : R := ∏ f ∈ F, (sF f : R) with hsdef
  have hsP : s ∉ P := by
    have : s ∈ P.primeCompl := Submonoid.prod_mem _ (fun f _ => (sF f).2)
    exact this
  obtain ⟨m, hm⟩ := hyh j
  have hz : (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single m ((y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hm
  have hz0 : (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m ≠ 0 := by
    intro h0
    have : y j = 0 := Subtype.ext (by rw [hz, h0, single_zero]; rfl)
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.parameter_ne_zero (fun j => algebraMap R (Localization.AtPrime P) (y j)) hrsp.1 hrsp.2 j (by
      simp only [this, map_zero])
  set hinv := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m) m
  have hzinv : (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * hinv = 1 := by rw [hz]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hz0 m
  set h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * hinv
  have hcol : ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h' * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro g hg
    have hgI : g ∈ Submodule.span R (F : Set R) := hspan ▸ Submodule.subset_span hg
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.mp hgI
    rw [← hcf]
    push_cast
    rw [Finset.mul_sum]
    refine Subalgebra.sum_mem _ (fun f hf => ?_)
    have hkey : (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * hinv * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        ((∏ f' ∈ F.erase f, (sF f' : R)) * bF f : R) := by
      have h1 : (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (∏ f' ∈ F.erase f, (sF f' : R) : R) * (sF f : R) := by
        rw [hsdef, ← Finset.prod_erase_mul _ _ hf]; push_cast; ring
      have h2 : ((sF f : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * f = (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * bF f := by
        have := congrArg Subtype.val (hbs f hf); push_cast at this; exact this
      rw [h1]; push_cast
      linear_combination ((∏ i ∈ F.erase f, ((sF i : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * hinv) * h2 +
        ((∏ i ∈ F.erase f, ((sF i : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (bF f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * hzinv
    rw [smul_eq_mul]; push_cast
    rw [show (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * hinv * ((cf f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * f) =
        (cf f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * hinv * f) by ring, hkey]
    exact Subalgebra.mul_mem _ (cf f).2 (Subtype.mem _)
  have hstr : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R := Ideal.subset_span ⟨y j, hj, h', hcol, by
    simp only [h']; rw [mul_comm (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), ← mul_assoc, hzinv, one_mul]⟩
  exact hsP (htr hstr)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddParameterGenerates
