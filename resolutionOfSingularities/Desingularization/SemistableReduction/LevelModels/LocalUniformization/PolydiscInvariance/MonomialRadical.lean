import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormalizedBlowupChartGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem mem_radical_unit_mul_pow {z : Subalgebra vk.integer K} {p j u : K} (hpj : p ∈ radical z {j}) (hu : IsUnitIn z u) (m : ℕ) :
    p ∈ radical z {u * j ^ m} := by
  obtain ⟨hp, N, r, hr, hN⟩ := mem_radical_singleton_iff.1 hpj
  refine mem_radical_singleton_iff.2 ⟨hp, N * m, r ^ m * u⁻¹, z.mul_mem (z.pow_mem hr m) hu.2.2, ?_⟩
  have hu0 := hu.2.1
  rw [pow_mul, hN, mul_pow]
  field_simp

theorem exists_monomial_mul_mem_of_isLocalizationOf_normalizedBlowupChart (hB : SpecLocalizationProperties vk) {R₀ z : Subalgebra vk.integer K} {T : Set K} {j p : K} (hR₀n : IsNormal R₀) (hTR : T ⊆ R₀)
    (hjR : j ∈ R₀) (hj0 : j ≠ 0) (hsz : IsLocalizationOf (normalizedBlowupChart R₀ T j) z) (hpz : p ∈ z) (hpj : p ∈ radical z {j}) :
    ∀ f ∈ z, ∃ b ∈ R₀, b ∈ monomials (principalIdeal p) z ∧ f * b ∈ R₀ := by
  intro f hf
  have haway := normalizedBlowupChart_le_away hB hR₀n hTR hjR hj0
  have hR₀z : R₀ ≤ z := ((le_normalization _).trans' (le_adjoinQuotients R₀ T j)).trans hsz.1
  obtain ⟨g, hg, s, hs, hsu, rfl⟩ := hsz.2 f hf
  obtain ⟨n, hn⟩ := (hB.mem_away hjR hj0).1 (haway hg)
  obtain ⟨n', hn'⟩ := (hB.mem_away hjR hj0).1 (haway hs)
  have hs0 := hsu.2.1
  refine ⟨j ^ n' * s * j ^ n, R₀.mul_mem hn' (R₀.pow_mem hjR n), ?_, ?_⟩
  · rw [mem_monomials_principalIdeal_iff hpz]
    refine ⟨hR₀z (R₀.mul_mem hn' (R₀.pow_mem hjR n)), by simp [hs0, hj0], ?_⟩
    have : j ^ n' * s * j ^ n = s * j ^ (n + n') := by ring
    rw [this]; exact mem_radical_unit_mul_pow hpj hsu _
  · have : g / s * (j ^ n' * s * j ^ n) = j ^ n * g * j ^ n' := by field_simp
    rw [this]; exact R₀.mul_mem hn (R₀.pow_mem hjR n')

theorem hasCoeffsIn_radical_of_mem_span_singleton (hSA : CoeffSpanProperties vk) {σ : Type} (τ : PowerSeriesHom vk K σ) {R₀ z : Subalgebra vk.integer K} {p : K} (hR₀z : R₀ ≤ z)
    (hpz : p ∈ z) (hkz : MapsCoeffsInto τ (z : Set K)) (hsc : ScalesByUnit (R₀ : Set K) τ p) :
    ∀ f ∈ span z {p}, HasCoeffsIn (radical z (span z {p})) (τ f) := by
  classical
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hf
  obtain ⟨u, hu, -, hτp⟩ := hsc
  have hprod : τ (r * p) = (τ r * u) * C p := by rw [map_mul, hτp]; ring
  have hC : HasCoeffsIn (span z {p}) (C p : MvPowerSeries σ K) := by
    intro d
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact mem_span_singleton_iff.2 ⟨1, z.one_mem, by ring⟩
    · exact mem_span_singleton_iff.2 ⟨0, z.zero_mem, by ring⟩
  have h1 : HasCoeffsIn (span z {p}) (τ (r * p)) := by
    rw [hprod]
    exact hSA.coefIn_mul (hasCoeffsIn_mul (hkz r hr) (hasCoeffsIn_mono hR₀z hu)) hC
  intro d
  have hd := h1 d
  have hspan : span z (span z {p}) = span z {p} := by unfold span; rw [Submodule.span_eq]
  exact ⟨span_subset_of_subset (Set.singleton_subset_iff.2 hpz) hd, 1, by rw [pow_one, hspan]; exact hd⟩

theorem radical_span_singleton_eq_of_mem_radical {R : Subalgebra vk.integer K} {p q : K} (hpq : p ∈ radical R {q}) (hqp : q ∈ radical R {p}) :
    radical R (span R {p}) = radical R {q} := by
  rw [radical_span]
  ext f
  exact ⟨fun h => mem_radical_singleton_trans h hpq, fun h => mem_radical_singleton_trans h hqp⟩

theorem isMonomial_iff_mem_monomials_principalIdeal (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (C0 : FramedSemistableRing η) {p : K} (hp : p ∈ C0.R)
    (hrad : radical C0.R (span C0.R {p}) = radical C0.R {algebraMap k K C0.ϖ * ∏ j, C0.x' j}) :
    ∀ m ∈ C0.R, C0.IsMonomial m ↔ m ∈ monomials (principalIdeal p) C0.R := by
  intro m hm
  have hx' : ∀ j, C0.x' j ∈ nonunitsIn C0.R := fun j => by
    rw [C0.maxl]; exact subset_span (Or.inr ⟨j, rfl⟩)
  have hq : algebraMap k K C0.ϖ * ∏ j, C0.x' j ∈ C0.R :=
    C0.R.mul_mem (algebraMap_mem_of_valuation_le_one C0.R C0.ϖlt.le) (C0.R.prod_mem fun j _ => (hx' j).1)
  obtain ⟨h1, h2⟩ := mem_radical_singleton_of_radical_span_eq hp hq hrad
  rw [(hR.mon C0).2.1 m hm, mem_monomials_principalIdeal_congr_of_mem_radical hp hq h1 h2]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
