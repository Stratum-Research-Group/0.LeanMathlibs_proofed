import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ComponentSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.eq_coordinate_mul_of_odd {Dset : Finset (Fin r)} {D : Fin r} (hD : D ∈ Dset) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R)
    (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ R) {lam : Fin r → ℤ} (hl : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam)
    (ho : Odd (lam D)) : ∃ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * w := by
  obtain ⟨v, hv, v', -, g, hg, -, -, -, hfe⟩ := hroot f hf lam hl
  rw [← Finset.mul_prod_erase Dset _ hD, Int.odd_iff.1 ho] at hfe
  refine ⟨(∏ x ∈ Dset.erase D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate x ^ Int.toNat (lam x % 2)) * v * g, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ hv) hg
    exact Subalgebra.prod_mem _ fun x hx =>
      Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_piInverted (hu x (Finset.mem_of_mem_erase hx))) _
  · rw [hfe]
    simp only [Int.toNat_one, pow_one]
    ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.oddIdeal_le_divisorIdeal {Dset : Finset (Fin r)} {D : Fin r} (hD : D ∈ Dset) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R)
    (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.span_le]
  rintro z ⟨n, hzn, hn⟩
  obtain ⟨w, hw, hzw⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.eq_coordinate_mul_of_odd hD hu hroot z.2 hzn hn
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff D (hu D hD) z).2 ⟨1, one_pos, w, hw, by rw [pow_one, hzw]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_of_mul_monomialPower (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {D : Fin r} (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (t c : R) (M : ℕ) (h : (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ M = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ :=
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow hc hπ D hu t).2 ⟨1, one_pos, c, c.2, M, by rw [pow_one, h]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] (I : Ideal A) (a : A) :
    algebraMap A (Localization.AtPrime P) a ∈ I.map (algebraMap A (Localization.AtPrime P)) ↔
      ∃ s ∉ P, s * a ∈ I := by
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
  rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_component_notMem_mul_mem (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} [P.IsPrime] {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J)
    {w : R} {m : Fin r → ℤ} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) {s : R} (hsP : s ∉ P) (hsw : s * w ∈ J) :
    ∃ q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q s ∉ P ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q s * w ∈ J := by
  obtain ⟨q, hq⟩ : ∃ q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q s ∉ P := by
    by_contra hall
    push Not at hall
    exact hsP (by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR s]; exact Ideal.sum_mem _ fun q _ => hall q)
  refine ⟨q, hq, ?_⟩
  have := hJ _ hsw (q + m) (hR _ (s * w).2 _)
  have e : (⟨_, hR _ (s * w).2 (q + m)⟩ : R) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR (q + m) (s * w) := rfl
  rw [e, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_of_isHomogeneousOfDegree hR _ _ hw, add_sub_cancel_right] at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_homogeneous_notMem_mul_mem_of_mul_mem (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} [P.IsPrime] {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J)
    {w : R} {m : Fin r → ℤ} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) {s : R} (hsP : s ∉ P) (hsw : s * w ∈ J) :
    ∃ (s' : R) (q : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (s' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q ∧ s' ∉ P ∧ s' * w ∈ J := by
  obtain ⟨q, h1, h2⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_component_notMem_mul_mem hR hJ hw hsP hsw
  exact ⟨_, q, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component q _, h1, h2⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_span_singleton (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Ideal.span {z}) := by
  intro f hf q h
  have hf' : f ∈ Ideal.span (Set.range (fun _ : Fin 1 => z)) := by rwa [Set.range_const]
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mem_span_of_homogeneous hR (fun _ : Fin 1 => z) (fun _ => ⟨n, hz⟩) hf' q
  rw [Set.range_const] at this
  exact this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
