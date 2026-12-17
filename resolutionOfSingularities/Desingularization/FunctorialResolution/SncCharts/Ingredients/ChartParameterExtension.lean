import Desingularization.FunctorialResolution.FormalTubes.PolynomialExtension.BlowupCharts
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.ChartEvaluation
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.CoordinateIdeals
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.DimensionOfQuotients
import Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.RegularSystemsOfQuotients
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.ChartParameterExtension
section

open IsLocalRing

universe u

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.blowupChartParameters_extend : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.BlowupChartParametersExtendToRegularSystem.{u} := by
  intro R _ _ _ m z hz hdim n i hi hnm Q hQ B F
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let p0 : Fin (k + 1) := ⟨i.val, hi⟩
  let ρ : Fin k → Fin m := fun l => Fin.castLE hnm (p0.succAbove l)
  have hρn : ∀ l, (ρ l).val < k + 1 := fun l => (p0.succAbove l).isLt
  have hρne : ∀ l, ρ l ≠ i := by
    intro l h
    apply Fin.succAbove_ne p0 l
    ext
    have := congrArg Fin.val h
    simpa [ρ, p0] using this
  have hρi : Function.Injective ρ := fun a b h =>
    Fin.succAbove_right_injective (Fin.castLE_injective hnm h)
  have hρs : ∀ j : Fin m, j.val < k + 1 → j ≠ i → ∃ l, ρ l = j := by
    intro j hj hji
    have hne : (⟨j.val, hj⟩ : Fin (k + 1)) ≠ p0 := by
      intro h; apply hji; ext; simpa [p0] using congrArg Fin.val h
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨l, by ext; simp [ρ, hl]⟩
  let S := Localization.AtPrime Q.asIdeal
  have hDR : IsDomain R := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isDomain_base hz hdim
  have : IsNoetherianRing B := _root_.Desingularization.FunctorialResolution.FormalTubes.PolynomialExtension.blowupChart_isNoetherianRing _ _
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing Q.asIdeal.primeCompl S inferInstance
  have : IsDomain (Localization.Away (z i)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_ne_zero hz hdim i))
  have : IsDomain B := inferInstance
  have : IsDomain S := inferInstance
  have hF : ∀ j, F j = algebraMap B S (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j) := by
    intro j
    by_cases h : j.val < k + 1 ∧ j ≠ i
    · simp only [F, dif_pos h]
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_lt z (k + 1) i h]
      rfl
    · simp only [F, dif_neg h]
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt z (k + 1) i h, ← IsScalarTower.algebraMap_apply]
  have hmem : ∀ j, F j ∈ maximalIdeal S ↔ _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j ∈ Q.asIdeal := fun j => by
    rw [hF]; exact IsLocalization.AtPrime.to_map_mem_maximal_iff S Q.asIdeal _
  have hGQ : ∀ j : Fin m, ¬ (j.val < k + 1 ∧ j ≠ i) → _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j ∈ Q.asIdeal := by
    intro j hj
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_of_not_lt z (k + 1) i hj, ← Ideal.mem_comap, hQ, ← hz]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hGi : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i i ∈ Q.asIdeal := hGQ i (fun h => h.2 rfl)
  let ι := {j : Fin m // F j ∈ maximalIdeal S ∧ j ≠ i}
  let x : S := F i
  let b : ι → S := fun j => F j.1
  have hx0 : x ≠ 0 := by
    have hinjS : Function.Injective (algebraMap B S) :=
      IsLocalization.injective S (Ideal.primeCompl_le_nonZeroDivisors Q.asIdeal)
    have hinjB : Function.Injective (algebraMap R B) := fun a c h =>
      _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.algebraMap_localizationAway_injective i hz hdim (congrArg Subtype.val h)
    simp only [x, hF, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_self]
    intro h
    rw [← map_zero (algebraMap B S), ← map_zero (algebraMap R B)] at h
    exact _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.coordinate_ne_zero hz hdim i (hinjB (hinjS h))
  have hxm : x ∈ maximalIdeal S := (hmem i).2 hGi
  have hbm : ∀ j : ι, b j ∈ maximalIdeal S := fun j => j.2.1
  let P : Set (Fin m) → Ideal B := fun E => Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i '' E)
  have hPQ : ∀ E : Set (Fin m), (∀ j ∈ E, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j ∈ Q.asIdeal) → P E ≤ Q.asIdeal := by
    intro E hE
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hE j hj
  have hdisj : ∀ E : Set (Fin m), (∀ j ∈ E, _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j ∈ Q.asIdeal) →
      Disjoint (Q.asIdeal.primeCompl : Set B) (P E : Set B) := by
    intro E hE
    rw [Set.disjoint_left]
    intro y hy hyP
    exact hy (hPQ E hE hyP)
  have hset : ∀ E : Set ι, insert x (b '' E) =
      (algebraMap B S) '' (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i '' insert i (Subtype.val '' E)) := by
    intro E
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.image_image]
    simp only [x, b, hF]
    try rfl
  have hEQ : ∀ E : Set ι, ∀ j ∈ insert i (Subtype.val '' E), _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j ∈ Q.asIdeal := by
    intro E j hj
    rcases hj with rfl | ⟨j', -, rfl⟩
    · exact hGi
    · exact (hmem j'.1).1 j'.2.1
  have hspanE : ∀ E : Set ι, Ideal.span (insert x (b '' E)) =
      Ideal.map (algebraMap B S) (P (insert i (Subtype.val '' E))) := by
    intro E
    rw [hset, ← Ideal.map_span]
  have hP : ∀ E : Finset ι, (Ideal.span (insert x (b '' (E : Set ι)))).IsPrime := by
    intro E
    rw [hspanE]
    exact IsLocalization.isPrime_of_isPrime_disjoint Q.asIdeal.primeCompl S _
      (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_chartCoordinates (k + 1) i hρn hρne hρs hz hdim hi hρi _ (Set.mem_insert _ _))
      (hdisj _ (hEQ _))
  have hN : ∀ (E : Finset ι) (j : ι), j ∉ E → b j ∉ Ideal.span (insert x (b '' (E : Set ι))) := by
    intro E j hj h
    rw [hspanE] at h
    have hprime : (P (insert i (Subtype.val '' (E : Set ι)))).IsPrime :=
      _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_chartCoordinates (k + 1) i hρn hρne hρs hz hdim hi hρi _ (Set.mem_insert i (Subtype.val '' (E : Set ι)))
    have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j.1 ∈ P (insert i (Subtype.val '' (E : Set ι))) := by
      rw [← IsLocalization.under_map_of_isPrime_disjoint Q.asIdeal.primeCompl S hprime (hdisj _ (hEQ _)),
        Ideal.mem_comap, ← hF]
      exact h
    refine _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate_notMem_span (k + 1) i hρn hρne hρs hz hdim hi hρi _ (Set.mem_insert _ _) j.1 ?_ h2
    rintro (h3 | ⟨j', hj', h3⟩)
    · exact j.2.2 h3
    · exact hj (Subtype.ext h3 ▸ hj')
  let Estar : Set (Fin m) := {j | _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i j ∈ Q.asIdeal}
  have hstar : Ideal.span (insert x (Set.range b)) = Ideal.map (algebraMap B S) (P Estar) := by
    show _ = Ideal.map (algebraMap B S) (Ideal.span (_root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.chartCoordinate z (k + 1) i '' Estar))
    rw [Ideal.map_span, Set.image_image]
    congr 1
    ext y
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_image, Estar, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨i, hGi, (hF i).symm⟩
      · exact ⟨j.1, (hmem j.1).1 j.2.1, (hF j.1).symm⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hji : j = i
      · rw [hji]; exact Or.inl (hF i).symm
      · exact Or.inr ⟨⟨j, (hmem j).2 hj, hji⟩, hF j⟩
  have : (P Estar).IsPrime := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isPrime_span_chartCoordinates (k + 1) i hρn hρne hρs hz hdim hi hρi _ hGi
  have : IsRegularRing (B ⧸ P Estar) :=
    _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.isRegularRing_quotient_span_chartCoordinates (k + 1) i hρn hρne hρs hz hdim hi hρi _ hGi (fun j hj => hGQ j (fun h => by omega))
  have key : ∃ (d : ℕ) (w' : Fin d → S ⧸ Ideal.span (insert x (Set.range b))),
      Ideal.span (Set.range w') = Ideal.map (Ideal.Quotient.mk (Ideal.span (insert x (Set.range b))))
        (maximalIdeal S) ∧ ringKrullDim (S ⧸ Ideal.span (insert x (Set.range b))) = d := by
    rw [hstar]
    exact _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_regular_system_localization_quotient Q.asIdeal (P Estar) (hPQ _ fun j hj => hj)
  obtain ⟨d, w', hw', hd⟩ := key
  obtain ⟨p, w, e, he, hspan, hdimS, hwx, hwb⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.CoordinateCharts.exists_regular_system_extending x hx0 hxm b hbm hP hN d w' hw' hd
  refine ⟨p, w, fun j => if h : j.1 = i then e none else e (some ⟨j.1, j.2, h⟩), hspan, hdimS, ?_, ?_⟩
  · intro a c hac
    by_cases ha : a.1 = i <;> by_cases hc : c.1 = i <;> simp only [ha, hc, dif_pos, dif_neg, not_false_eq_true] at hac
    · exact Subtype.ext (ha.trans hc.symm)
    · exact absurd (he hac) (by simp)
    · exact absurd (he hac) (by simp)
    · have := Option.some_injective _ (he hac)
      have h2 : a.1 = c.1 := congrArg (fun t : ι => t.1) this
      exact Subtype.ext h2
  · intro j
    by_cases h : j.1 = i
    · simp only [h, dif_pos]
      rw [hwx]
    · simp only [h, dif_neg, not_false_eq_true]
      rw [hwb]

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.ChartParameterExtension
