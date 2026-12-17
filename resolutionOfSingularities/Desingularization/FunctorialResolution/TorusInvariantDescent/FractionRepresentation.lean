import Desingularization.FunctorialResolution.TorusInvariantDescent.FractionMap
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.LaurentEmbedding
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.NormalizedChartIdeals Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts AddMonoidAlgebra

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
  {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))

theorem coaction_homogeneousElement (x : K) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (degreeZeroElement Q x)) = single 0 (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (degreeZeroElement Q x)) := by
  rw [TorusGradedCharts.chartCoaction.eq_1]
  erw [IsLocalization.Away.lift_eq]
  rw [TorusGradedCharts.reesCoactionToChart.eq_1, RingHom.comp_apply]
  unfold degreeZeroElement
  split_ifs with h
  · rw [TorusGradedCharts.reesCoaction_reesMonomial Q h]
    simp [TorusGradedCharts.castPair]
    rfl
  · simp

theorem tubeFittingIdeal_homogeneous (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) (s : Finset ℕ)
    (e : ℕ → K) :
    (weightedFittingIdeal k Q hc hc' s e).map (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc') ≤
      (weightedFittingIdeal k Q hc hc' s e).map (algebraMap _ (AddMonoidAlgebra (Q.Chart hc hc') (ℤ × ℤ))) := by
  exact Desingularization.FunctorialResolution.NormalizedChartCompatibility.map_weightedFittingIdeal_homogeneous_le Q hc hc' k hFG s e

section

variable [IsLocalization (nonZeroDivisors A) K] {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS)
  (hbB : c * c' ∈ 𝔠 * (𝔠 * IS)) (hnz : c * c' ∈ nonZeroDivisors A)
  (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc') (hXX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)

private lemma awayToFraction_mul_invSelf_pow_aux {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (b : A) (hb : b ∈ nonZeroDivisors A) (x : K) (j : ℕ) :
    Desingularization.FunctorialResolution.ChainConstruction.awayToFraction b hb
        (algebraMap K (Localization.Away (algebraMap A K b)) x * IsLocalization.Away.invSelf (algebraMap A K b) ^ j) =
      x * Ring.inverse (algebraMap A K b) ^ j := by
  have hu : IsUnit (algebraMap A K b) := IsLocalization.map_units K (⟨b, hb⟩ : nonZeroDivisors A)
  have h1 := congrArg (Desingularization.FunctorialResolution.ChainConstruction.awayToFraction b hb)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K b)) (algebraMap A K b))
  rw [map_mul, map_one, Desingularization.FunctorialResolution.ChainConstruction.awayToFraction.eq_1] at h1
  erw [IsLocalization.Away.lift_eq] at h1
  rw [map_mul, map_pow, Desingularization.FunctorialResolution.ChainConstruction.awayToFraction.eq_1]
  erw [IsLocalization.Away.lift_eq]
  congr 2
  · apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu]
    exact h1

include hQ hbB hXX in
theorem exists_fraction_representation (r : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      ρ r = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∧
      chartInclusion (𝔠 * (𝔠 * IS)) (c * c') hnz r = x * Ring.inverse (algebraMap A K (c * c')) ^ j := by
  obtain ⟨hinj, hfwd, hrange⟩ := hXX
  obtain ⟨j, x, hx, hρr⟩ := (hrange (ρ r)).mpr ⟨r, rfl⟩
  refine ⟨j, x, hx, hρr, ?_⟩
  have hmem : algebraMap K (Localization.Away (algebraMap A K (c * c'))) x *
      IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ j ∈
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') := by
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.mem_normalizedBlowupChart_iff' _ _ hbB]
    refine ⟨j, x, ?_, rfl⟩
    have hx' : x ∈ (Q.piece (j, j) : Set K) := hx
    rw [hQ.2 (j, j)] at hx'
    have e : (𝔠 * (𝔠 * IS)) ^ j = 𝔠 ^ ((j, j).1 + (j, j).2) * IS ^ (j, j).2 := by
      simp only [mul_pow, pow_add]
      ring
    rw [e]
    exact hx'
  have hy := hfwd j x hx ⟨_, hmem⟩ rfl
  have hr : r = ⟨_, hmem⟩ := hinj (hρr.trans hy.symm)
  rw [hr, chartInclusion_apply]
  exact awayToFraction_mul_invSelf_pow_aux _ hnz x j

theorem chart_fraction_eq {j₀ j₁ : ℕ} {x₀ x₁ : K} (hx₀ : x₀ ∈ Q.piece (j₀, j₀)) (hx₁ : x₁ ∈ Q.piece (j₁, j₁)) {ν : ℕ × ℕ}
    {xa xb : K} (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν) (hB : IsUnit (algebraMap A K (c * c')))
    (h : x₀ * Ring.inverse (algebraMap A K (c * c')) ^ j₀ * xb = x₁ * Ring.inverse (algebraMap A K (c * c')) ^ j₁ * xa) :
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₀) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j₀ *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₁) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j₁ *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) := by
  set u := algebraMap A K (c * c') with hu_def
  have hinv : Ring.inverse u * u = 1 := Ring.inverse_mul_cancel u hB
  have hK : x₀ * xb * u ^ j₁ = x₁ * xa * u ^ j₀ := by
    calc x₀ * xb * u ^ j₁ = x₀ * xb * u ^ j₁ * (Ring.inverse u * u) ^ j₀ := by
          rw [hinv, one_pow, mul_one]
      _ = (x₀ * Ring.inverse u ^ j₀ * xb) * u ^ j₀ * u ^ j₁ := by ring
      _ = (x₁ * Ring.inverse u ^ j₁ * xa) * u ^ j₀ * u ^ j₁ := by rw [h]
      _ = x₁ * xa * u ^ j₀ * (Ring.inverse u * u) ^ j₁ := by ring
      _ = x₁ * xa * u ^ j₀ := by rw [hinv, one_pow, mul_one]
  have key : Q.generator hx₀ * Q.generator hb * (Q.generator hc * Q.generator hc') ^ j₁ =
      Q.generator hx₁ * Q.generator ha * (Q.generator hc * Q.generator hc') ^ j₀ := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial_pow_diagonal,
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coe_reesMonomial_pow_diagonal]
    simp only [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
    rw [← hu_def, hK]
    congr 1
    ext <;> simp <;> ring
  have hgs := IsLocalization.Away.mul_invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  have E := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) key
  simp only [map_mul, map_pow] at E hgs
  set G := algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc) *
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc')
  set s := IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')
  calc _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₀) * s ^ j₀ *
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) * (G * s) ^ j₁ := by
          rw [hgs, one_pow, mul_one]
    _ = (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₀) *
          algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) * G ^ j₁) * (s ^ j₀ * s ^ j₁) := by ring
    _ = (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₁) *
          algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * G ^ j₀) * (s ^ j₀ * s ^ j₁) := by
          rw [← E]
    _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx₁) * s ^ j₁ *
          algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * (G * s) ^ j₀ := by ring
    _ = _ := by rw [hgs, one_pow, mul_one]

private lemma piece_pow_mem_aux {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) (n : ℕ) : x ^ n ∈ Q.piece (n * j, n * j) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact Q.one_mem_piece
  | succ n ih =>
    have h := Q.mul_mem_piece _ _ _ _ ih hx
    rw [pow_succ]
    convert h using 2
    ext <;> simp [Nat.succ_mul]

private lemma generator_pow_aux {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) (n : ℕ) :
    Q.generator (piece_pow_mem_aux Q hx n) = Q.generator hx ^ n := by
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_pow]
  congr 1

include hQ hbB hXX in
theorem embeddingRelation_fractionMap (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) (hg : IsUnit (chartInclusion (𝔠 * (𝔠 * IS)) (c * c') hnz g))
    (y : Localization.Away g) (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν)
    (hy : _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.fractionMap (𝔠 * (𝔠 * IS)) (c * c') hnz g hg y * xb = xa) :
    Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))
        (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha)) := by
  have hu : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  obtain ⟨n, r, hyr⟩ := IsLocalization.Away.surj g y
  obtain ⟨jr, xr, hxr, hρr, hir⟩ := exists_fraction_representation Q hc hc' hQ hbB hnz ρ hXX r
  obtain ⟨jg, xg, hxg, hρg, hig⟩ := exists_fraction_representation Q hc hc' hQ hbB hnz ρ hXX g
  have hK : chartInclusion (𝔠 * (𝔠 * IS)) (c * c') hnz r * xb =
      xa * chartInclusion (𝔠 * (𝔠 * IS)) (c * c') hnz g ^ n := by
    have h := congrArg (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.fractionMap (𝔠 * (𝔠 * IS)) (c * c') hnz g hg) hyr
    rw [map_mul (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.fractionMap (𝔠 * (𝔠 * IS)) (c * c') hnz g hg),
      map_pow (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.fractionMap (𝔠 * (𝔠 * IS)) (c * c') hnz g hg),
      fractionMap_algebraMap, fractionMap_algebraMap] at h
    rw [← h, mul_right_comm, hy]
  rw [hir, hig] at hK
  have hK' : xr * Ring.inverse (algebraMap A K (c * c')) ^ jr * xb =
      xg ^ n * Ring.inverse (algebraMap A K (c * c')) ^ (n * jg) * xa := by
    rw [hK]
    ring
  have hC := chart_fraction_eq Q hc hc' hxr (piece_pow_mem_aux Q hxg n) ha hb hu hK'
  rw [generator_pow_aux Q hxg n] at hC
  have hChart : ρ r * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb) =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ha) * ρ g ^ n := by
    rw [hρr, hρg, hC, map_pow]
    ring
  have hU : IsUnit (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (ρ g)).pow n
  have hmap : Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) ^ n =
      algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ r) := by
    have e1 : ∀ z, Localization.awayMap ρ g (algebraMap _ (Localization.Away g) z) =
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ z) := fun z => IsLocalization.map_eq _ _
    have h := congrArg (Localization.awayMap ρ g) hyr
    rw [map_mul (Localization.awayMap ρ g), map_pow (Localization.awayMap ρ g), e1, e1] at h
    exact h
  apply hU.mul_right_cancel
  calc _ = (Localization.awayMap ρ g y * algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)) (ρ g) ^ n) *
        algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))
          (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) := by ring
    _ = algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))
          (ρ r * algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hb)) := by
          rw [hmap]
          exact (map_mul _ _ _).symm
    _ = _ := by
      rw [hChart, map_mul (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g))),
        map_pow (algebraMap (Q.Chart hc hc') (Localization.Away (ρ g)))]

end

end

end Desingularization.FunctorialResolution.TorusInvariantDescent
