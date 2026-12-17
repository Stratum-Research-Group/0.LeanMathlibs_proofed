import Desingularization.SemistableReduction.PolydiscInvariance.MonomialUnitQuotients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_of_mul_mem_of_prime_div {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ) {x : K} (hx : x ∈ z) (hxn : ¬ Desingularization.LogRegularModels.IsUnitIn ξ x)
    (hprime : ∀ f ∈ z, ∀ g ∈ z, f * g / x ∈ z → f / x ∈ z ∨ g / x ∈ z) (hx0 : x ≠ 0)
    {h : K} (hh : h ∈ ξ) (hxh : x * h ∈ z) : h ∈ z := by
  obtain ⟨g, hg, s, hs, hsu, rfl⟩ := hzξ.2 h hh
  have hs0 := hsu.2.1
  have heq : x * (g / s) * s / x = g := by field_simp
  rcases hprime _ hxh s hs (by rw [heq]; exact hg) with h1 | h1
  · have : x * (g / s) / x = g / s := by field_simp
    rwa [this] at h1
  · exfalso
    apply hxn
    have hmul : x * (s / x) = s := by field_simp
    exact isUnitIn_of_mul_left (hzξ.1 hx) (hzξ.1 h1) (by rw [hmul]; exact hsu)

theorem mem_of_pow_mul_mem_of_prime_div {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ) {x : K} (hx : x ∈ z) (hxn : ¬ Desingularization.LogRegularModels.IsUnitIn ξ x)
    (hprime : ∀ f ∈ z, ∀ g ∈ z, f * g / x ∈ z → f / x ∈ z ∨ g / x ∈ z) (hx0 : x ≠ 0) (n : ℕ) :
    ∀ h ∈ ξ, x ^ n * h ∈ z → h ∈ z := by
  induction n with
  | zero => intro h _ hh; simpa using hh
  | succ n ih =>
    intro h hh hxh
    have h1 : x ^ n * h ∈ ξ := ξ.mul_mem (ξ.pow_mem (hzξ.1 hx) n) hh
    have h2 : x * (x ^ n * h) ∈ z := by rw [← mul_assoc, ← pow_succ']; exact hxh
    exact ih h hh (mem_of_mul_mem_of_prime_div hzξ hx hxn hprime hx0 h1 h2)

theorem mem_of_prod_pow_mul_mem_of_prime_div {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ) {ι : Type*} (s : Finset ι) (x : ι → K)
    (c : ι → ℕ) (hx : ∀ l, x l ∈ z) (hxn : ∀ l, ¬ Desingularization.LogRegularModels.IsUnitIn ξ (x l))
    (hprime : ∀ l, ∀ f ∈ z, ∀ g ∈ z, f * g / x l ∈ z → f / x l ∈ z ∨ g / x l ∈ z) (hx0 : ∀ l, x l ≠ 0) :
    ∀ h ∈ ξ, (∏ l ∈ s, x l ^ c l) * h ∈ z → h ∈ z := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h _ hh; simpa using hh
  | @insert a s ha ih =>
    intro h hh hxh
    rw [Finset.prod_insert ha, mul_assoc] at hxh
    have h1 : (∏ l ∈ s, x l ^ c l) * h ∈ ξ :=
      ξ.mul_mem (ξ.prod_mem fun l _ => ξ.pow_mem (hzξ.1 (hx l)) _) hh
    exact ih h hh (mem_of_pow_mul_mem_of_prime_div hzξ (hx a) (hxn a) (hprime a) (hx0 a) (c a) _ h1 hxh)

theorem mem_radical_unit_mul_pow {z : Subalgebra k K} {p j u : K} (hpj : p ∈ Desingularization.LogRegularModels.radical z {j}) (hu : Desingularization.LogRegularModels.IsUnitIn z u) (m : ℕ) :
    p ∈ Desingularization.LogRegularModels.radical z {u * j ^ m} := by
  obtain ⟨hp, N, r, hr, hN⟩ := mem_radical_singleton_iff.1 hpj
  refine mem_radical_singleton_iff.2 ⟨hp, N * m, r ^ m * u⁻¹, z.mul_mem (z.pow_mem hr m) hu.2.2, ?_⟩
  have hu0 := hu.2.1
  rw [pow_mul, hN, mul_pow]
  field_simp

theorem exists_monomial_denominator_of_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) {R₀ z : Subalgebra k K} {T : Set K} {j p : K} (hR₀n : IsNormal R₀) (hTR : T ⊆ R₀)
    (hjR : j ∈ R₀) (hj0 : j ≠ 0) (hsz : IsLocalizationOf (normalizedBlowupChart R₀ T j) z) (hpz : p ∈ z) (hpj : p ∈ Desingularization.LogRegularModels.radical z {j}) :
    ∀ f ∈ z, ∃ b ∈ R₀, b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) z ∧ f * b ∈ R₀ := by
  intro f hf
  have haway := normalizedBlowupChart_le_away hB hR₀n hTR hjR hj0
  have hR₀z : R₀ ≤ z := ((le_normalization _).trans' (le_adjoinDiv R₀ T j)).trans hsz.1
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

theorem hasCoeffsIn_radical_of_mem_spanIn (hSA : CoeffSpanProperties k) {σ : Type} (τ : SeriesAlgHom k K σ) {R₀ z : Subalgebra k K} {p : K} (hR₀z : R₀ ≤ z)
    (hpz : p ∈ z) (hkz : PreservesCoeffs τ (z : Set K)) (hsc : MapsToUnitMultiple (R₀ : Set K) τ p) :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn z {p}, HasCoeffsIn (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.spanIn z {p})) (τ f) := by
  classical
  intro f hf
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hf
  obtain ⟨u, hu, -, hτp⟩ := hsc
  have hprod : τ (r * p) = (τ r * u) * C p := by rw [map_mul, hτp]; ring
  have hC : HasCoeffsIn (Desingularization.LogRegularModels.spanIn z {p}) (C p : MvPowerSeries σ K) := by
    intro d
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact mem_spanIn_singleton_iff.2 ⟨1, z.one_mem, by ring⟩
    · exact mem_spanIn_singleton_iff.2 ⟨0, z.zero_mem, by ring⟩
  have h1 : HasCoeffsIn (Desingularization.LogRegularModels.spanIn z {p}) (τ (r * p)) := by
    rw [hprod]
    exact hSA.coefIn_mul (hasCoeffsIn_mul (hkz r hr) (hasCoeffsIn_mono hR₀z hu)) hC
  intro d
  have hd := h1 d
  have hspan : Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.spanIn z {p}) = Desingularization.LogRegularModels.spanIn z {p} := by unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]
  exact ⟨spanIn_subset (Set.singleton_subset_iff.2 hpz) hd, 1, by rw [pow_one, hspan]; exact hd⟩

theorem radical_spanIn_eq_of_mem_radical {R : Subalgebra k K} {p q : K} (hpq : p ∈ Desingularization.LogRegularModels.radical R {q}) (hqp : q ∈ Desingularization.LogRegularModels.radical R {p}) :
    Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {p}) = Desingularization.LogRegularModels.radical R {q} := by
  rw [radical_spanIn]
  ext f
  exact ⟨fun h => mem_radical_singleton_trans h hpq, fun h => mem_radical_singleton_trans h hqp⟩

theorem isMonomial_iff_mem_monomials_of_radical_eq (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (C0 : LogCoordinateSystem η) {p : K} (hp : p ∈ C0.R)
    (hrad : Desingularization.LogRegularModels.radical C0.R (Desingularization.LogRegularModels.spanIn C0.R {p}) = Desingularization.LogRegularModels.radical C0.R {∏ i, C0.x i}) :
    ∀ m ∈ C0.R, C0.IsMonomial m ↔ m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) C0.R := by
  intro m hm
  have hq : ∏ i, C0.x i ∈ C0.R := C0.R.prod_mem fun i _ => ((hR.mon C0).1 i).1
  obtain ⟨h1, h2⟩ := mem_radical_singleton_of_radical_eq hp hq hrad
  rw [(hR.mon C0).2.1 m hm, mem_monomials_principalIdeal_congr hp hq h1 h2]

end
end Desingularization.SemistableReduction.CubeTranslations.ChartComesFromInvariantBlowup
