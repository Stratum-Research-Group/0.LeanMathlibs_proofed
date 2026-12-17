import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.CompleteRing
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

variable (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) [Fact p.Prime] [MixedCharValuedField p w]

abbrev tiltMaximalIdeal : Type u := FractionRing (tiltIntegers p w)

theorem nonZeroDivisors_le_supp : nonZeroDivisors (tiltIntegers p w) ≤ (tiltValuation p w).supp.primeCompl := fun _ hx h =>
  nonZeroDivisors.ne_zero hx (tiltValuation_eq_zero.1 ((Valuation.mem_supp_iff _ _).1 h))

noncomputable def tiltFieldValuation : Valuation (tiltMaximalIdeal p w) ℝ≥0 :=
  (tiltValuation p w).extendToLocalization (nonZeroDivisors_le_supp p w) (tiltMaximalIdeal p w)

variable {p w}

@[simp] theorem fracValuation_algebraMap (z : tiltIntegers p w) : tiltFieldValuation p w (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z) = tiltValuation p w z :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ z

theorem exists_div (x : tiltMaximalIdeal p w) : ∃ a b : tiltIntegers p w, b ≠ 0 ∧
    x = algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) a / algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) b := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := tiltIntegers p w) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩

theorem algebraMap_ne_zero {b : tiltIntegers p w} (hb : b ≠ 0) : algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) b ≠ 0 :=
  fun h => hb (IsFractionRing.injective (tiltIntegers p w) (tiltMaximalIdeal p w) (by rw [h, map_zero]))

theorem integers_fracValuation : (tiltFieldValuation p w).Integers (tiltIntegers p w) where
  hom_inj := IsFractionRing.injective (tiltIntegers p w) (tiltMaximalIdeal p w)
  map_le_one z := by rw [fracValuation_algebraMap]; exact tiltValuation_le_one z
  exists_of_le_one := by
    intro r hr
    obtain ⟨a, b, hb, rfl⟩ := exists_div r
    have hb' : tiltValuation p w b ≠ 0 := fun h => hb (tiltValuation_eq_zero.1 h)
    rw [map_div₀, fracValuation_algebraMap, fracValuation_algebraMap, div_le_one₀ (pos_iff_ne_zero.2 hb')] at hr
    obtain ⟨c, rfl⟩ := dvd_of_valuation_le hr
    exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ (algebraMap_ne_zero hb)]⟩

theorem isComplete_fracValuation : PositiveCharacteristic.IsCompleteValuation (tiltFieldValuation p w) := by
  intro a ha
  obtain ⟨N, hN⟩ := ha 1 one_pos
  have hc : ∀ k, ∃ c : tiltIntegers p w, N ≤ k → algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) c = a k - a N := by
    intro k
    by_cases hk : N ≤ k
    · obtain ⟨c, hc⟩ := integers_fracValuation.exists_of_le_one (hN k hk N le_rfl).le
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  obtain ⟨b, hb⟩ := isComplete_valuation (p := p) (w := w) c (fun ε hε => by
    obtain ⟨M, hM⟩ := ha ε hε
    refine ⟨max N M, fun m hm n hn => ?_⟩
    rw [← fracValuation_algebraMap, map_sub, hc m (le_of_max_le_left hm), hc n (le_of_max_le_left hn),
      sub_sub_sub_cancel_right]
    exact hM m (le_of_max_le_right hm) n (le_of_max_le_right hn))
  refine ⟨a N + algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) b, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hb ε hε
  refine ⟨max N M, fun n hn => ?_⟩
  have h1 := hM n (le_of_max_le_right hn)
  rw [← fracValuation_algebraMap, map_sub, hc n (le_of_max_le_left hn)] at h1
  rwa [← sub_sub]

instance instPerfectRingTiltMaximalIdeal : PerfectRing (tiltMaximalIdeal p w) p :=
  PerfectRing.ofSurjective (tiltMaximalIdeal p w) p fun x => by
    obtain ⟨a, b, hb, rfl⟩ := exists_div x
    refine ⟨algebraMap _ _ (tiltPthRoot 1 a) / algebraMap _ _ (tiltPthRoot 1 b), ?_⟩
    rw [frobenius_def, div_pow, ← map_pow, ← map_pow]
    have h1 := rootComponent_pow 1 a
    have h2 := rootComponent_pow 1 b
    rw [pow_one] at h1 h2
    rw [h1, h2]

instance instPerfectFieldTiltMaximalIdeal : PerfectField (tiltMaximalIdeal p w) := PerfectRing.toPerfectField (tiltMaximalIdeal p w) p

theorem untilt_ne_zero {z : tiltIntegers p w} (hz : z ≠ 0) : untilt p w z ≠ 0 := fun h => by
  have h1 := valuation_untilt z
  rw [h, map_zero] at h1
  exact hz (tiltValuation_eq_zero.1 h1.symm)

variable (p w) in
noncomputable def untiltField : tiltMaximalIdeal p w →*₀ Ω :=
  let f := IsLocalization.toLocalizationMap (nonZeroDivisors (tiltIntegers p w)) (tiltMaximalIdeal p w)
  have h : ∀ s : nonZeroDivisors (tiltIntegers p w), IsUnit (untilt p w s) := fun s =>
    isUnit_iff_ne_zero.2 (untilt_ne_zero (nonZeroDivisors.ne_zero s.2))
  { f.lift h with
    map_zero' := by
      have := f.lift_eq h 0
      rw [untilt_zero] at this
      convert this
      simp [f] }

@[simp] theorem untiltField_algebraMap (z : tiltIntegers p w) :
    untiltField p w (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z) = untilt p w z :=
  Submonoid.LocalizationMap.lift_eq _ _ z

theorem norm_fracSharp (x : tiltMaximalIdeal p w) : w (untiltField p w x) = tiltFieldValuation p w x := by
  obtain ⟨a, b, -, rfl⟩ := exists_div x
  simp only [map_div₀, untiltField_algebraMap, fracValuation_algebraMap, valuation_untilt]

theorem fracSharp_surjective [HasPthRoots p Ω] : Function.Surjective (untiltField p w) := fun x => by
  rcases le_total (w x) 1 with h | h
  · obtain ⟨z, hz⟩ := exists_untilt_eq (p := p) h
    exact ⟨algebraMap _ _ z, by rw [untiltField_algebraMap, hz]⟩
  · have h' : w x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    obtain ⟨z, hz⟩ := exists_untilt_eq (p := p) h'
    exact ⟨(algebraMap _ _ z)⁻¹, by rw [map_inv₀, untiltField_algebraMap, hz, inv_inv]⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting
