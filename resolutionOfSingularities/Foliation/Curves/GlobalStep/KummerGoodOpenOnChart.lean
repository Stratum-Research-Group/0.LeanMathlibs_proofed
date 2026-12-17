import Foliation.Curves.GlobalStep.GoodConditionOpen
import Foliation.Curves.GlobalStep.KummerStepLemmas
import Foliation.Compat.Valuations.DerivationExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Compat.Patching

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem derivation_ext_of_finite_extension [CharZero k] [FiniteDimensional K L] (δ δ' : Derivation k L L)
    (h : ∀ a : K, δ (algebraMap K L a) = δ' (algebraMap K L a)) : δ = δ' := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  exact Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.ext_of_formallyUnramified δ δ' h

variable [Desingularization.PerfectBaseField k]

theorem isKummerGoodAt_of_isGoodLogRegularPoint {D : Derivation k K K} {l fπ : K} {r : ℕ} {n : Fin r → L} {a : Fin r → ℕ}
    {c0 : Fin r → ℤ} {A y : Subalgebra k K} (hy : y ∈ spec A) (δ0 : Derivation k L L)
    (huniq : ∀ δ : Derivation k L L, (∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a')) → δ = δ0)
    (hu : ∃ u : L, u ≠ 0 ∧ IsIntegral y u ∧ IsIntegral y u⁻¹ ∧ algebraMap K L fπ = u * ∏ i, n i ^ a i)
    (hG : ∀ R ∈ spec (normalizationIn L A), SubringLiesOver R y → IsGoodLogRegularPoint ((∏ i, n i ^ c0 i)⁻¹ • δ0) n R) :
    IsKummerGoodAt D l fπ L n a c0 y := by
  intro Ot hOt
  have hOt' : ∀ x, x ∈ Ot ↔ IsIntegral y x := fun x => by
    rw [← SetLike.mem_coe, hOt]; exact exists_monic_iff_isIntegral L y x
  obtain ⟨u, hu0, hu1, hu2, hu3⟩ := hu
  refine ⟨⟨u, hu0, (hOt' u).2 hu1, (hOt' _).2 hu2, hu3⟩, fun M hM => ?_⟩
  obtain ⟨hsp, hov⟩ := localizationAt_maximal_mem_spec_normalizationIn hy Ot hOt' M hM
  obtain ⟨hreg, hv2, hθ, hlog, hgood⟩ := hG _ hsp hov
  refine ⟨hreg, hv2, fun δ hδ => ?_⟩
  rw [huniq δ hδ]
  exact ⟨hθ, hlog, hgood⟩

theorem isGoodLogRegularPoint_of_isKummerGoodAt {D : Derivation k K K} {l fπ : K} {r : ℕ} {n : Fin r → L} {a : Fin r → ℕ}
    {c0 : Fin r → ℤ} {A y : Subalgebra k K} (hy : y ∈ spec A) (δ0 : Derivation k L L)
    (hδ0 : ∀ a' : K, δ0 (algebraMap K L a') = algebraMap K L (l * D a')) (hK : IsKummerGoodAt D l fπ L n a c0 y) :
    (∃ u : L, u ≠ 0 ∧ IsIntegral y u ∧ IsIntegral y u⁻¹ ∧ algebraMap K L fπ = u * ∏ i, n i ^ a i) ∧
    ∀ R ∈ spec (normalizationIn L A), SubringLiesOver R y → IsGoodLogRegularPoint ((∏ i, n i ^ c0 i)⁻¹ • δ0) n R := by
  obtain ⟨Ot, hOt⟩ := exists_normalisation_subalgebra y L
  have hOt' : ∀ x, x ∈ Ot ↔ IsIntegral y x := fun x => by
    rw [← SetLike.mem_coe, hOt]; exact exists_monic_iff_isIntegral L y x
  obtain ⟨⟨u, hu0, hu1, hu2, hu3⟩, hM⟩ := hK Ot hOt
  refine ⟨⟨u, hu0, (hOt' u).1 hu1, (hOt' _).1 hu2, hu3⟩, fun R hR hov => ?_⟩
  obtain ⟨M, hMm, rfl⟩ := exists_maximal_eq_localizationAt_of_subringLiesOver hy Ot hOt' hR hov
  obtain ⟨hreg, hv2, hd⟩ := hM M hMm
  obtain ⟨hθ, hlog, hgood⟩ := hd δ0 hδ0
  exact ⟨hreg, hv2, hθ, hlog, hgood⟩

theorem exists_away_isIntegral {A y : Subalgebra k K} (hA : IsAffineChart A) (hy : y ∈ spec A) {u : L} (hu1 : IsIntegral y u) :
    ∃ s ∈ A, IsUnitIn y s ∧ ∀ y' ∈ spec (away A s), IsIntegral y' u := by
  obtain ⟨s, hsA, hsU, hs⟩ := exists_isUnitIn_mul_isIntegral hy hu1
  refine ⟨s, hsA, hsU, fun y' hy' => ?_⟩
  rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hA hsA hsU.2.1).2] at hy'
  obtain ⟨hy'A, hs'⟩ := hy'
  have h1 : IsIntegral y' (algebraMap K L s * u) := isIntegral_of_le_subalgebra' (Localizations.le_of_mem_spec hy'A) hs
  have h2 : IsIntegral y' (algebraMap K L s⁻¹) := isIntegral_algebraMap_of_mem' hs'.2.2
  have e : u = algebraMap K L s⁻¹ * (algebraMap K L s * u) := by
    rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hsU.2.1), one_mul]
  rw [e]; exact h2.mul h1

theorem mem_spec_away_of_mem_spec_away_mul {A : Subalgebra k K} (hA : IsAffineChart A) {s t : K} (hs : s ∈ A) (ht : t ∈ A)
    (h0 : s * t ≠ 0) {y' : Subalgebra k K} (hy' : y' ∈ spec (away A (s * t))) :
    y' ∈ spec (away A s) ∧ y' ∈ spec (away A t) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  rw [(hb.away_chart hA (A.mul_mem hs ht) h0).2] at hy'
  obtain ⟨hy'A, hu⟩ := hy'
  have hAy := Localizations.le_of_mem_spec hy'A
  have hsU := Localizations.IsUnitIn.of_mul_left hu (hAy hs) (hAy ht)
  have htU := Localizations.IsUnitIn.of_mul_left (show IsUnitIn y' (t * s) by rw [mul_comm]; exact hu) (hAy ht) (hAy hs)
  exact ⟨by rw [(hb.away_chart hA hs hsU.2.1).2]; exact ⟨hy'A, hsU⟩,
    by rw [(hb.away_chart hA ht htU.2.1).2]; exact ⟨hy'A, htU⟩⟩

theorem exists_away_isKummerGoodAt [CharZero k] [FiniteDimensional K L] (D : Derivation k K K) (l fπ : K) {r : ℕ}
    (n : Fin r → L) (a : Fin r → ℕ) (c0 : Fin r → ℤ) {A y : Subalgebra k K} (hA : IsAffineChart A) (hy : y ∈ spec A)
    (hnA : ∀ i, n i ∈ normalizationIn L A) (hn0 : ∀ i, n i ≠ 0) (hK : IsKummerGoodAt D l fπ L n a c0 y) :
    ∃ s ∈ A, IsUnitIn y s ∧ ∀ y' ∈ spec (away A s), IsKummerGoodAt D l fπ L n a c0 y' := by
  obtain ⟨δ0, hδ0⟩ := exists_derivation_extension_finite D l L
  have huniq : ∀ δ : Derivation k L L, (∀ a' : K, δ (algebraMap K L a') = algebraMap K L (l * D a')) →
      δ = δ0 := fun δ hδ => derivation_ext_of_finite_extension δ δ0 (fun a' => by rw [hδ, hδ0])
  obtain ⟨⟨u, hu0, hu1, hu2, hu3⟩, hG⟩ := isGoodLogRegularPoint_of_isKummerGoodAt hy δ0 hδ0 hK
  obtain ⟨s1, hs1, hs1U, hP1⟩ := exists_away_neighbourhood_of_open_fibre hA hy (IsGoodLogRegularPoint ((∏ i, n i ^ c0 i)⁻¹ • δ0) n)
    (fun R hR hg => holdsNear_isGoodLogRegularPoint (isChart_normalizationIn hA) hR _ n hnA hn0 hg) hG
  obtain ⟨s2, hs2, hs2U, hP2⟩ := exists_away_isIntegral hA hy hu1
  obtain ⟨s3, hs3, hs3U, hP3⟩ := exists_away_isIntegral hA hy hu2
  have hU : IsUnitIn y (s1 * s2 * s3) := Localizations.IsUnitIn.mul (Localizations.IsUnitIn.mul hs1U hs2U) hs3U
  refine ⟨s1 * s2 * s3, A.mul_mem (A.mul_mem hs1 hs2) hs3, hU, fun y' hy' => ?_⟩
  have h12 : s1 * s2 ≠ 0 := mul_ne_zero hs1U.2.1 hs2U.2.1
  obtain ⟨hy'12, hy'3⟩ := mem_spec_away_of_mem_spec_away_mul hA (A.mul_mem hs1 hs2) hs3 hU.2.1 hy'
  obtain ⟨hy'1, hy'2⟩ := mem_spec_away_of_mem_spec_away_mul hA hs1 hs2 h12 hy'12
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hy'A : y' ∈ spec A := by
    rw [(hb.away_chart hA hs1 hs1U.2.1).2] at hy'1; exact hy'1.1
  exact isKummerGoodAt_of_isGoodLogRegularPoint hy'A δ0 huniq ⟨u, hu0, hP2 y' hy'2, hP3 y' hy'3, hu3⟩ (hP1 y' hy'1)

end

end Foliation.Curves.GlobalStep
