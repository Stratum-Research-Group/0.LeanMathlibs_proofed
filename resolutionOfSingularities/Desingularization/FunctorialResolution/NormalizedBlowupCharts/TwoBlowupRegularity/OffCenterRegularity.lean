import Desingularization.FunctorialResolution.NormalizedBlowupCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.DenominatorsOfBlowupSteps
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.LocalizationSandwich
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.OffCenterRegularity
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_denominator_after_blowup (R₀ Y : Subalgebra A K) {T : Subalgebra A K}
    (hR₀ : ∀ x : K, IsIntegral R₀ x → x ∈ R₀)
    {m : ℕ} (nG : Fin m → K) (l : Fin m) (hnY : ∀ m', nG m' ∈ Y) (hu : IsUnit (nG l))
    (hYT : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (Y : Set K) (Set.range nG) (nG l) : Subalgebra A K) ≤ T)
    (P : Ideal T) [P.IsPrime] {d : K} (hd : d ∈ R₀) (hdT : d ∈ T) (hdP : (⟨d, hdT⟩ : T) ∉ P)
    (hY : Y ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra R₀ hd) (hnP : (⟨nG l, hYT (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup (hnY l))⟩ : T) ∉ P) :
    ∃ (d' : K) (hd' : d' ∈ R₀) (hdT' : d' ∈ T), (⟨d', hdT'⟩ : T) ∉ P ∧
      (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (Y : Set K) (Set.range nG) (nG l) : Subalgebra A K) ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra R₀ hd' := by
  obtain ⟨a, ha⟩ := hY (hnY l)
  have hnT : nG l ∈ T := hYT (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup (hnY l))
  refine ⟨d * (d ^ a * nG l), R₀.mul_mem hd ha, T.mul_mem hdT (T.mul_mem (T.pow_mem hdT a) hnT), ?_, ?_⟩
  · intro h
    have e : (⟨d * (d ^ a * nG l), T.mul_mem hdT (T.mul_mem (T.pow_mem hdT a) hnT)⟩ : T) =
        (⟨d, hdT⟩ : T) * ((⟨d, hdT⟩ : T) ^ a * ⟨nG l, hnT⟩) := Subtype.ext (by simp)
    rw [e] at h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact hdP h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact hdP (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
    · exact hnP h
  · refine _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.relIntegralClosure_le_awaySubalgebra R₀ (Algebra.adjoin A ((Y : Set K) ∪
      (fun n => n * Ring.inverse (nG l)) '' Set.range nG)) _ hR₀ ?_
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨n, ⟨m', rfl⟩, rfl⟩)
    · exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra_le_of_mul R₀ hd ha (hY hx)
    · obtain ⟨b, hb⟩ := hY (hnY m')
      have hzq : nG l * (nG m' * Ring.inverse (nG l)) = nG m' := by
        rw [mul_comm (nG m'), ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
      exact ⟨b + 1, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.pow_mul_ratio_mem R₀ hd hzq a b ha hb⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isRegularLocalRing_off_center (IS : Ideal A) (X X' T : Subalgebra A K) (hR₀ : ∀ x : K, IsIntegral X x → x ∈ X)
    (hreg : ∀ (q : Ideal X) [q.IsPrime], ¬ IS.map (algebraMap A X) ≤ q →
      IsRegularLocalRing (Localization.AtPrime q))
    {mn : ℕ} (nnG : Fin mn → K) (l : Fin mn)
    (hX' : X' = _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (X : Set K) (Set.range nnG) (nnG l))
    (hn : ∀ m, nnG m ∈ X) (hnu : IsUnit (nnG l))
    (hcos1 : ∃ e : ℕ, ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span X (Set.range nnG))
    {mJ : ℕ} (JG : Fin mJ → K) (l' : Fin mJ)
    (hT : T = _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (X' : Set K) (Set.range JG) (JG l'))
    (hJ : ∀ m, JG m ∈ X') (hJu : IsUnit (JG l'))
    (hcos2 : ∃ e : ℕ, ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span X' (Set.range JG))
    (P : Ideal T) [P.IsPrime] (hP : ¬ IS.map (algebraMap A T) ≤ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hXX'' : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (X : Set K) (Set.range nnG) (nnG l) : Subalgebra A K) ≤ X' := hX' ▸ le_refl _
  have hXX' : X ≤ X' := fun x hx => hXX'' (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup hx)
  have hX'T'' : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (X' : Set K) (Set.range JG) (JG l') : Subalgebra A K) ≤ T := hT ▸ le_refl _
  have hX'T : X' ≤ T := fun x hx => hX'T'' (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup hx)
  rw [Ideal.map_le_iff_le_comap] at hP
  obtain ⟨s₀, hs₀, hs₀P⟩ := SetLike.not_le_iff_exists.1 hP
  rw [Ideal.mem_comap] at hs₀P
  have key : ∀ (x y : T) (e : ℕ), x * y = algebraMap A T s₀ ^ e → y ∉ P := fun x y e hxy =>
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.notMem_right_of_mul_eq hxy (fun h => hs₀P (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h))
  have h1T : (1 : K) ∈ T := T.one_mem
  have h1P : (⟨1, h1T⟩ : T) ∉ P := fun h => ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have h1 : X ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra X X.one_mem := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.le_awaySubalgebra X X.one_mem
  obtain ⟨e₁, he₁⟩ := hcos1
  obtain ⟨t₁, ht₁, et₁⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_mul_eq_of_mem_span X X' hXX' nnG l hnu
    (fun m => hXX'' (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.div_mem_normalizedBlowup ⟨m, rfl⟩)) (he₁ _ (Ideal.pow_mem_pow hs₀ e₁))
  have hYT : (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.normalizedBlowup (X : Set K) (Set.range nnG) (nnG l) : Subalgebra A K) ≤ T :=
    fun x hx => hX'T (hXX'' hx)
  have hnP : (⟨nnG l, hYT (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup (hn l))⟩ : T) ∉ P :=
    key ⟨t₁, hX'T ht₁⟩ _ e₁ (Subtype.ext (by simp [et₁]))
  obtain ⟨d₂, hd₂, hd₂T, hd₂P, h2⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_denominator_after_blowup X X hR₀ nnG l hn hnu hYT P X.one_mem h1T h1P h1 hnP
  have h2' : X' ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra X hd₂ := hX' ▸ h2
  obtain ⟨e₂, he₂⟩ := hcos2
  obtain ⟨t₂, ht₂, et₂⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_mul_eq_of_mem_span X' T hX'T JG l' hJu
    (fun m => hX'T'' (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.div_mem_normalizedBlowup ⟨m, rfl⟩)) (he₂ _ (Ideal.pow_mem_pow hs₀ e₂))
  have hJP : (⟨JG l', hX'T'' (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup (hJ l'))⟩ : T) ∉ P :=
    key ⟨t₂, ht₂⟩ _ e₂ (Subtype.ext (by simp [et₂]))
  obtain ⟨d₃, hd₃, hd₃T, hd₃P, h3⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_denominator_after_blowup X X' hR₀ JG l' hJ hJu hX'T'' P hd₂ hd₂T hd₂P h2' hJP
  have h3' : T ≤ _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra X hd₃ := hT ▸ h3
  have hRT : X ≤ T := fun x hx => hX'T (hXX' hx)
  obtain ⟨φ⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.localization_equiv_of_sandwich X T hRT P hd₃ hd₃P (fun x hx => h3' hx)
  have hq : ¬ IS.map (algebraMap A X) ≤ P.comap (Subalgebra.inclusion hRT) := by
    intro h
    have h' := h (Ideal.mem_map_of_mem (algebraMap A X) hs₀)
    rw [Ideal.mem_comap] at h'
    have : Subalgebra.inclusion hRT (algebraMap A X s₀) = algebraMap A T s₀ := Subtype.ext rfl
    rw [this] at h'
    exact hs₀P h'
  have := hreg (P.comap (Subalgebra.inclusion hRT)) hq
  exact IsRegularLocalRing.of_ringEquiv φ

end

end Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.OffCenterRegularity
