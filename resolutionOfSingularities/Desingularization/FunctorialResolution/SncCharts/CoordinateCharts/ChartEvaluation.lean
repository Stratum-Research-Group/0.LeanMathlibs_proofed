import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KernelOfEvaluation
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.KillingVariables
import Desingularization.PrimeSpanHeight.CoordinateImageSpan
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ChartEvaluation
section

open MvPolynomial IsLocalRing

universe u

variable {R : Type u} [CommRing R] {m : ℕ} (z : Fin m → R) (n : ℕ) (i : Fin m)

abbrev _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateCentre : Ideal R := Ideal.span (z '' {j | j.val < n})

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing := _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateCentre z n) (z i)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate (j : Fin m) : Localization.Away (z i) :=
  algebraMap R (Localization.Away (z i)) (z j) * IsLocalization.Away.invSelf (z i)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate_mem {j : Fin m} (hj : j.val < n) : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i j ∈ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i :=
  Algebra.subset_adjoin ⟨z j, Ideal.subset_span ⟨j, hj, rfl⟩, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mul_quotientCoordinate (j : Fin m) :
    algebraMap R (Localization.Away (z i)) (z i) * _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i j = algebraMap R (Localization.Away (z i)) (z j) := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate, mul_comm (algebraMap R _ (z j)), ← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate (j : Fin m) : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i :=
  if h : j.val < n ∧ j ≠ i then ⟨_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i j, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate_mem z n i h.1⟩ else algebraMap R _ (z j)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_lt {j : Fin m} (h : j.val < n ∧ j ≠ i) : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j = ⟨_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i j, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate_mem z n i h.1⟩ := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate, dif_pos h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt {j : Fin m} (h : ¬ (j.val < n ∧ j ≠ i)) : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j = algebraMap R _ (z j) := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate, dif_neg h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_self : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i i = algebraMap R _ (z i) := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt z n i (fun h => h.2 rfl)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.algebraMap_eq_chartCoordinate_mul {j : Fin m} (h : j.val < n ∧ j ≠ i) :
    algebraMap R (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i) (z j) = _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i i * _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i j := by
  apply Subtype.ext
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_self, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_lt z n i h, Subalgebra.coe_mul]
  change algebraMap R (Localization.Away (z i)) (z j) = algebraMap R _ (z i) * _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i j
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mul_quotientCoordinate]

variable {k : ℕ} (ρ : Fin k → Fin m)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation : MvPolynomial (Fin k) R →ₐ[R] _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i := aeval fun l => _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z n i (ρ l)

variable {ρ}
variable (hρn : ∀ l, (ρ l).val < n) (hρne : ∀ l, ρ l ≠ i)

include hρn hρne in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_apply_coe (f : MvPolynomial (Fin k) R) :
    ((_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ f : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i) : Localization.Away (z i)) = aeval (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i ∘ ρ) f := by
  have : (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i).val.comp (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ) = aeval (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i ∘ ρ) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation, AlgHom.comp_apply, aeval_X, Function.comp_apply]
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_lt z n i ⟨hρn l, hρne l⟩]
    rfl
  exact congrArg (fun φ : MvPolynomial (Fin k) R →ₐ[R] Localization.Away (z i) => φ f) this

variable (hρs : ∀ j : Fin m, j.val < n → j ≠ i → ∃ l, ρ l = j)

include hρn hρne hρs in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_surjective : Function.Surjective (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ) := by
  have hle : (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing z n i) ≤ (aeval (R := R) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i ∘ ρ)).range := by
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.blowupChartRing, _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases hji : j = i
      · subst hji
        rw [IsLocalization.Away.mul_invSelf]
        exact Subalgebra.one_mem _
      · obtain ⟨l, rfl⟩ := hρs j hj hji
        exact ⟨X l, by simp [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate]⟩
    | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) hx
  intro b
  obtain ⟨f, hf⟩ := hle b.2
  exact ⟨f, Subtype.ext (by rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_apply_coe z n i hρn hρne]; exact hf)⟩

variable [IsLocalRing R] [IsNoetherianRing R]
variable {z}
variable (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m)

include hz hdim in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_coordinates (S : Set (Fin m)) : (Ideal.span (z '' S)).IsPrime := by
  classical
  have := _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hz hdim S.toFinset
  rwa [Set.coe_toFinset] at this

include hz hdim in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_notMem_span (S : Set (Fin m)) (j : Fin m) (hj : j ∉ S) : z j ∉ Ideal.span (z '' S) := by
  classical
  have := _root_.Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem hz hdim S.toFinset j (by simpa using hj)
  rwa [Set.coe_toFinset] at this

include hz hdim in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isDomain_base : IsDomain R := by
  have := _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal z hz hdim
  exact _root_.Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain R

include hz hdim in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_ne_zero (j : Fin m) : z j ≠ 0 := by
  intro h
  have := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_notMem_span hz hdim ∅ j (Set.notMem_empty j)
  rw [Set.image_empty, Ideal.span_empty, h] at this
  exact this (Ideal.zero_mem _)

include hz hdim in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.algebraMap_localizationAway_injective : Function.Injective (algebraMap R (Localization.Away (z i))) := by
  have := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isDomain_base hz hdim
  exact IsLocalization.injective (Localization.Away (z i))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_ne_zero hz hdim i))

variable (hi : i.val < n)

include hz hdim hρn hρne hρs hi in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mem_map_C_of_chartEvaluation_eq_zero (f : MvPolynomial (Fin k) R) (hρi : Function.Injective ρ) (hf : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation z n i ρ f = 0) :
    f ∈ Ideal.map (C : R →+* MvPolynomial (Fin k) R) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinateCentre z n) := by
  have hS : insert i (Set.range ρ) = {j : Fin m | j.val < n} := by
    ext j
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact hi
      · exact hρn l
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · exact Or.inr (hρs j hj hji)
  have key := (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.kernel_aeval_chart_eq z i (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.quotientCoordinate z i) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_coordinates hz hdim) (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_notMem_span hz hdim)
    (fun a ha => by rw [(injective_iff_map_eq_zero _).1 (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.algebraMap_localizationAway_injective i hz hdim) a ha]; exact Ideal.zero_mem _)
    (fun j _ => _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.mul_quotientCoordinate z i j) k ρ hρi hρne).1 f
  rw [hS] at key
  apply key
  rw [← _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartEvaluation_apply_coe z n i hρn hρne, hf]
  rfl

end

end Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ChartEvaluation
