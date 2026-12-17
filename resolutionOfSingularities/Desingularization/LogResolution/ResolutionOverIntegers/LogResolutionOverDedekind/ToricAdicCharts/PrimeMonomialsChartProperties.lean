import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FacetPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals

theorem primeMonomialsAtUnitLocus_of_chartMonomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hM : ChartMonomialProperties Λ) : PrimeMonomialsAtUnitLocus Λ := by
  intro p _ κ _ _ red ee m₀ sb t₀ ph hB K _ _ _ π m D V A r Q e α β hnu hV hAV T hBd hU R hR hαR hCS u hu hRu hαu n t φ ht hφ hφu hδ hdec
  obtain ⟨hexp, hval, -, -, hd, -, hf⟩ := hM p κ red ee m₀ sb t₀ ph hB K A Q e α β hnu T R hR hαR
  have : IsNoetherianRing Λ := hB.noeth
  have hEu : ∀ q ∈ Q, unitMonomial e q ∈ u := fun q hq => unitMonomial_mem_of_mem_spec T hu hq
  have hEn : ∀ i, unitMonomial e (t i) ∈ nonUnitsIn u := fun i => ⟨hEu _ (ht i), fun hU' => by
    have := hφu i (t i) (ht i) hU'; rw [hδ i i, if_pos rfl] at this; exact one_ne_zero this⟩
  have hfac : ∀ i, ∃ η : Subalgebra Λ K, u ≤ η ∧ (∀ a ∈ Q, φ i a = 0 → IsUnitIn η (unitMonomial e a)) ∧
      ¬ IsUnitIn η (unitMonomial e (t i)) ∧
      (∀ R' ∈ spec A, (∀ q ∈ Q, φ i q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R') → R' ≤ η) ∧
      (∀ y ∈ nonUnitsIn η, y ∈ spanIn η {unitMonomial e (t i)}) := by
    intro i
    obtain ⟨η, -, hU1, hN1, hle, hsp⟩ := exists_facet_point T hR hCS hexp hval hd hf (φ i) (hφ i)
    have huη : u ≤ η := hle u hu (fun q hq hφq => ⟨hEu q hq, fun hU' => by
      obtain ⟨y, hy, hqy⟩ := exists_unitMonomial_eq_mul_of_facet_ne_zero hEu ht hφu hδ hdec i hq hφq
      rw [hqy] at hU'
      exact (hEn i).2 (isUnitIn_of_isUnitIn_mul (hEu _ (ht i)) hy hU')⟩)
    have hti : φ i (t i) ≠ 0 := by rw [hδ i i, if_pos rfl]; exact one_ne_zero
    refine ⟨η, huη, hU1, hN1 _ (ht i) hti, hle, hsp _ (fun a ha h => ?_)⟩
    obtain ⟨y, hy, hay⟩ := exists_unitMonomial_eq_mul_of_facet_ne_zero hEu ht hφu hδ hdec i ha h
    exact mem_spanIn_singleton.2 ⟨y, huη hy, by rw [hay, mul_comm]⟩
  obtain ⟨⟨C, hCQ⟩, -⟩ := hU u hu hαu
  have hpt : IsChartPoint u := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.isChartPoint_and_exists_eq_div_of_isNormalVariety hV (hAV hu)).1
  have hS : IsPositiveOrthant C := hCQ
  have hxu : ∀ j, C.boundaryEquation j ∈ u := fun j => (boundaryEquation_mem_nonUnitsIn hpt C hS j).1
  have hπu : π u ⊆ u := by
    rw [(hBd u hu).1]; intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton.1 hz
    exact u.mul_mem hs (hEu α T.αmem)
  have hbd : ∀ i, ∀ c : K, unitMonomial e (t i) ∈ spanIn u {c} → boundaryIdealWithDivisors π D u ⊆ radicalIn u {c} := by
    intro i c hct z hz
    have hzu : z ∈ u := boundaryIdealWithDivisors_subset hπu hz
    have h1 : z ∈ radicalIn u (boundaryIdealWithDivisors π D u) := ⟨hzu, 1, by rw [pow_one]; exact Submodule.subset_span hz⟩
    rw [(hBd u hu).2] at h1
    obtain ⟨-, N, hN⟩ := h1
    obtain ⟨M, hM⟩ := T.βint.2 (t i) (ht i)
    obtain ⟨c1, hc1, e1⟩ := mem_spanIn_singleton.1 hN
    obtain ⟨c2, hc2, e2⟩ := mem_spanIn_singleton.1 hct
    have hsplit : unitMonomial e (M • β) = unitMonomial e (M • β - t i) * unitMonomial e (t i) := by
      rw [← unitMonomial_add, sub_add_cancel]
    refine ⟨hzu, N * M, mem_spanIn_singleton.2 ⟨c1 ^ M * unitMonomial e (M • β - t i) * c2,
      u.mul_mem (u.mul_mem (u.pow_mem hc1 _) (hEu _ hM)) hc2, ?_⟩⟩
    rw [pow_mul, e1, mul_pow, ← unitMonomial_nsmul, hsplit, e2]
    ring
  have hsplit : ∀ (b : Fin C.r → ℤ), b ∈ C.Q → ∀ l, 0 < b l →
      unitMonomial C.e b = C.boundaryEquation l * unitMonomial C.e (b - Pi.single l 1) ∧ unitMonomial C.e (b - Pi.single l 1) ∈ u := by
    intro b hb l hl
    have hb0 := (hS b).1 hb
    have hmem : b - Pi.single l 1 ∈ C.Q := (hS _).2 (fun l' => by
      by_cases h : l' = l
      · rw [h, Pi.sub_apply, Pi.single_eq_same]; omega
      · rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]; exact hb0 l')
    refine ⟨?_, C.mem _ hmem⟩
    show unitMonomial C.e b = (C.e l : K) * _
    rw [← unitMonomial_single C.e l, ← unitMonomial_add]
    congr 1; abel
  have hprime : ∀ i, IsPrimeSpanIn u (unitMonomial e (t i)) := by
    intro i
    obtain ⟨η, huη, -, htN, hle, hsp⟩ := hfac i
    have ht0 : unitMonomial e (t i) ≠ 0 := unitMonomial_ne_zero e _
    obtain ⟨a, haQ, w, hw, hwa⟩ := C.mono _ (hEu _ (ht i)) ht0 (hbd i _ (mem_spanIn_singleton_self _))
    have ha0 : ∀ j, 0 ≤ a j := (hS a).1 haQ
    obtain ⟨j, hjpos, hjN⟩ : ∃ j, 0 < a j ∧ ¬ IsUnitIn η (C.boundaryEquation j) := by
      by_contra hcon
      push Not at hcon
      apply htN
      rw [hwa]
      exact isUnitIn_mul (isUnitIn_mono huη hw) (isUnitIn_unitMonomial_of_nonneg C.e a ha0 hcon)
    obtain ⟨hxj, hrest⟩ := hsplit a haQ j hjpos
    have hccu : w * unitMonomial C.e (a - Pi.single j 1) ∈ u := u.mul_mem hw.1 hrest
    have hetx : unitMonomial e (t i) = (w * unitMonomial C.e (a - Pi.single j 1)) * C.boundaryEquation j := by
      rw [hwa]; show w * unitMonomial C.e a = _; rw [hxj]; ring
    have hxjη : C.boundaryEquation j ∈ nonUnitsIn η := ⟨huη (hxu j), hjN⟩
    have hccU : IsUnitIn u (w * unitMonomial C.e (a - Pi.single j 1)) := by
      by_contra hnot
      have hcc0 : w * unitMonomial C.e (a - Pi.single j 1) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hetx; exact ht0 hetx
      have hct : unitMonomial e (t i) ∈ spanIn u {w * unitMonomial C.e (a - Pi.single j 1)} :=
        mem_spanIn_singleton.2 ⟨C.boundaryEquation j, hxu j, by rw [hetx, mul_comm]⟩
      obtain ⟨a', haQ', w', hw', hwa'⟩ := C.mono _ hccu hcc0 (hbd i _ hct)
      have ha0' : ∀ j, 0 ≤ a' j := (hS a').1 haQ'
      obtain ⟨j', hj'pos⟩ : ∃ j', 0 < a' j' := by
        by_contra hcon
        push Not at hcon
        apply hnot
        rw [hwa']
        exact isUnitIn_mul hw' (isUnitIn_unitMonomial_of_nonneg C.e a' ha0' (fun l hl => absurd hl (not_lt.2 (hcon l))))
      obtain ⟨hxj', hrest'⟩ := hsplit a' haQ' j' hj'pos
      have hetx2 : unitMonomial e (t i) = (w' * unitMonomial C.e (a' - Pi.single j' 1)) * C.boundaryEquation j' * C.boundaryEquation j := by
        rw [hetx, hwa']; show w' * unitMonomial C.e a' * C.boundaryEquation j = _; rw [hxj']; ring
      have hdu : w' * unitMonomial C.e (a' - Pi.single j' 1) ∈ u := u.mul_mem hw'.1 hrest'
      by_cases hjj : j' = j
      · rw [hjj] at hetx2 hdu
        obtain ⟨g, hg, hgx⟩ := mem_spanIn_singleton.1 (hsp _ hxjη)
        apply htN
        refine isUnitIn_of_isUnitIn_mul (huη (hEu _ (ht i))) (η.mul_mem (η.mul_mem hg hg) (huη hdu)) ?_
        have h3 : unitMonomial e (t i) = (w' * unitMonomial C.e (a' - Pi.single j 1)) * (g * unitMonomial e (t i)) *
            (g * unitMonomial e (t i)) := by rw [← hgx]; exact hetx2
        have h4 : unitMonomial e (t i) * 1 =
            unitMonomial e (t i) * (unitMonomial e (t i) * (g * g * (w' * unitMonomial C.e (a' - Pi.single j 1)))) := by
          rw [mul_one]; conv_lhs => rw [h3]
          ring
        rw [← mul_left_cancel₀ ht0 h4]
        exact isUnitIn_one η
      · obtain ⟨O, hOA, -, hON, hOU⟩ := exists_mem_spec_of_isPrimeSpanIn hu (boundaryEquation_mem_nonUnitsIn hpt C hS j') (isPrimeSpanIn_boundaryEquation hpt C hS j')
        have htO : unitMonomial e (t i) ∈ spanIn u {C.boundaryEquation j'} :=
          mem_spanIn_singleton.2 ⟨(w' * unitMonomial C.e (a' - Pi.single j' 1)) * C.boundaryEquation j, u.mul_mem hdu (hxu j),
            by rw [hetx2]; ring⟩
        have hOη : O ≤ η := hle O hOA (fun q hq hφq => by
          obtain ⟨y, hy, hqy⟩ := exists_unitMonomial_eq_mul_of_facet_ne_zero hEu ht hφu hδ hdec i hq hφq
          refine hON _ (hEu q hq) ?_
          obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton.1 htO
          exact mem_spanIn_singleton.2 ⟨s * y, u.mul_mem hs hy, by rw [hqy, hse]; ring⟩)
        exact hjN (isUnitIn_mono hOη (hOU _ (hxu j) (boundaryEquation_notMem_spanIn hpt C hS (Ne.symm hjj))))
    rw [hetx]
    exact isPrimeSpanIn_unit_mul (isPrimeSpanIn_boundaryEquation hpt C hS j) hccU
  refine ⟨hprime, fun i i' hii' hmem => ?_⟩
  obtain ⟨η, huη, hU1, htN, -, -⟩ := hfac i'
  obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton.1 hmem
  have hUi : IsUnitIn η (unitMonomial e (t i)) := hU1 _ (ht i) (by rw [hδ i' i, if_neg (Ne.symm hii')])
  rw [hse] at hUi
  exact htN (isUnitIn_of_isUnitIn_mul (huη (hEu _ (ht i'))) (huη hs) (by rw [mul_comm]; exact hUi))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.FaceIdeals
