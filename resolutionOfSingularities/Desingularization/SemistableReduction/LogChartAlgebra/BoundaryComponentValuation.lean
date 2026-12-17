import Desingularization.SemistableReduction.LogChartAlgebra.MonomialGenerator
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {T : Set K} {x : K} : x ∈ Desingularization.LogRegularModels.spanIn R T ↔ x ∈ Submodule.span R T := Iff.rfl

theorem spanIn_subset_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  intro x hx
  rw [mem_spanIn_iff_mem_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : r • x = (⟨r, h r.2⟩ : S) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem subset_spanIn (R : Subalgebra k K) (T : Set K) : T ⊆ Desingularization.LogRegularModels.spanIn R T := fun _ h => Submodule.subset_span h

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  rw [mem_spanIn_iff_mem_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

noncomputable def radicalOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  Ideal.radical (Submodule.comap (Algebra.linearMap R K) (Submodule.span R T))

theorem mem_radical_iff_exists_mem_radicalOfSpan {R : Subalgebra k K} {T : Set K} {f : K} :
    f ∈ Desingularization.LogRegularModels.radical R T ↔ ∃ x : R, x ∈ radicalOfSpan R T ∧ (x : K) = f := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨⟨f, hf⟩, ⟨n, by rw [mem_spanIn_iff_mem_span] at hn; simpa [Submodule.mem_comap] using hn⟩, rfl⟩
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    exact ⟨x.2, n, by rw [mem_spanIn_iff_mem_span]; simpa [Submodule.mem_comap] using hn⟩

theorem spanIn_subset_radical {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.radical R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R T := by
  have hN : S ⊆ (Submodule.map (Algebra.linearMap R K) (radicalOfSpan R T) : Set K) := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := mem_radical_iff_exists_mem_radicalOfSpan.1 (h hf)
    exact ⟨x, hx, rfl⟩
  intro f hf
  have := Submodule.span_le.2 hN hf
  obtain ⟨x, hx, rfl⟩ := this
  exact mem_radical_iff_exists_mem_radicalOfSpan.2 ⟨x, hx, rfl⟩

theorem radical_subset_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.radical R T ⊆ Desingularization.LogRegularModels.radical S T := by
  rintro f ⟨hf, n, hn⟩; exact ⟨h hf, n, spanIn_subset_of_le h T hn⟩

theorem radical_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : Desingularization.LogRegularModels.radical R T ⊆ Desingularization.LogRegularModels.radical R T' := by
  rintro f ⟨hf, n, hn⟩; exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_radical {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : T ⊆ Desingularization.LogRegularModels.radical R T :=
  fun f hf => ⟨hT hf, 1, by rw [pow_one]; exact subset_spanIn R T hf⟩

theorem isUnit_of_mem_radical_span_singleton {R : Subalgebra k K} {m f : K} (hm : m ∈ R) (hf : f ∈ Desingularization.LogRegularModels.radical R {m}) (hu : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R m := by
  obtain ⟨_, n, hn⟩ := hf
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton_iff.1 hn
  exact isUnit_right_of_isUnit_mul hr hm (by rw [← hr']; exact isUnit_pow hu n)

theorem radical_singleton_subset_nonUnits {R : Subalgebra k K} {m : K} (hm : m ∈ Desingularization.LogRegularModels.nonUnits R) : Desingularization.LogRegularModels.radical R {m} ⊆ Desingularization.LogRegularModels.nonUnits R :=
  fun f hf => ⟨hf.1, fun hu => hm.2 (isUnit_of_mem_radical_span_singleton hm.1 hf hu)⟩

theorem isUnit_of_isUnit_pow {R : Subalgebra k K} {x : K} (hx : x ∈ R) {n : ℕ} (hn : 0 < n) (h : Desingularization.LogRegularModels.IsUnitIn R (x ^ n)) : Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isUnit_left_of_isUnit_mul hx (pow_mem hx m) (by rw [← pow_succ']; exact h)

theorem isUnit_coe_iff (R : Subalgebra k K) (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨_, h0, hi⟩
    have e1 : x * ⟨_, hi⟩ = 1 := Subtype.ext (by simp only [MulMemClass.coe_mul, OneMemClass.coe_one]; exact mul_inv_cancel₀ h0)
    exact ⟨⟨x, ⟨_, hi⟩, e1, by rw [mul_comm]; exact e1⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    have h0 : ((u : R) : K) ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    refine ⟨(u : R).2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem dominates_self (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem generator_mem_nonUnits {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg : IsMonomialGenerator π ξ g) : g ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨hg.1.1, hg.2.1⟩

theorem subset_nonUnits_of_isBoundaryComponent {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hc : IsBoundaryComponent π ξ) : π ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ := by
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  exact fun f hf => radical_singleton_subset_nonUnits (generator_mem_nonUnits hg) (hg.1.2.2 hf)

theorem not_isUnit_monomial_of_le_of_not_isUnit_generator {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ ξ' : Subalgebra k K} {g m : K} (hg : IsMonomialGenerator π ξ g) (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ)
    (hmu : ¬ Desingularization.LogRegularModels.IsUnitIn ξ m) (hle : ξ ≤ ξ') (hg' : ¬ Desingularization.LogRegularModels.IsUnitIn ξ' g) : ¬ Desingularization.LogRegularModels.IsUnitIn ξ' m := by
  intro hu
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero, div_one] at hn; exact hmu hn
  have h0 := isMonomialGenerator_ne_zero hg
  apply hg'
  refine isUnit_of_isUnit_pow (hle hg.1.1) (Nat.pos_of_ne_zero hn0) ?_
  have : g ^ n = m / (m / g ^ n) := by
    have hm0 := ne_zero_of_mem_monomials hm
    field_simp
  rw [this]; exact isUnit_div hu (isUnit_of_le hle hn)

theorem eq_of_mem_spec_of_not_isUnit_generator (hB : SubalgebraSpectrumProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ ξ' : Subalgebra k K} {g : K} (hloc : IsLocalSubalgebra ξ)
    (hc : IsBoundaryComponent π ξ) (hg : IsMonomialGenerator π ξ g) (h' : ξ' ∈ Desingularization.LogRegularModels.spec ξ) (hg' : ¬ Desingularization.LogRegularModels.IsUnitIn ξ' g) : ξ' = ξ := by
  obtain ⟨hloc', hle, _⟩ := hB.spec_iff.1 h'
  have hT : Desingularization.LogRegularModels.nonUnits ξ ∩ Desingularization.LogRegularModels.monomials π ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ' := fun m hm => ⟨hle hm.2.1, not_isUnit_monomial_of_le_of_not_isUnit_generator hg hm.2 hm.1.2 hle hg'⟩
  have hdom : Desingularization.LogRegularModels.Dominates ξ' ξ := by
    refine ⟨hle, fun x hx => ⟨hle hx.1, fun hu => ?_⟩⟩
    obtain ⟨_, n, hn⟩ := hc.1.2 hx
    have h1 : x ^ n ∈ Desingularization.LogRegularModels.nonUnits ξ' := by
      rw [← hB.nonU_add hloc']
      exact Submodule.span_mono hT (spanIn_subset_of_le hle _ hn)
    exact h1.2 (isUnit_pow hu n)
  exact (hB.centre hloc' hle).unique ⟨h', dominates_self ξ'⟩ ⟨hB.self hloc, hdom⟩

theorem isDiscreteValuationRing_of_isBoundaryComponent (hB : SubalgebraSpectrumProperties k) (hK : KrullProperty k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : IsPoint ξ) (hc : IsBoundaryComponent π ξ) :
    IsDiscreteValuationRing ξ := by
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  have hloc := (hB.pt hp).1
  exact (hK.minimal hp hg.1.1 (isMonomialGenerator_ne_zero hg) (hB.self hloc) hg.2.1).2
    (fun ξ' h1 h2 => eq_of_mem_spec_of_not_isUnit_generator hB hloc hc hg h1 h2)

theorem exists_generator_isUnit_div_pow {ξ : Subalgebra k K} [IsDiscreteValuationRing ξ] :
    ∃ w : K, w ∈ ξ ∧ w ≠ 0 ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ w ∧ ∀ x ∈ ξ, x ≠ 0 → ∃ n : ℕ, Desingularization.LogRegularModels.IsUnitIn ξ (x / w ^ n) := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hw0 : (w : K) ≠ 0 := fun h => hw.ne_zero (Subtype.ext h)
  refine ⟨w, w.2, hw0, fun h => hw.not_isUnit ((isUnit_coe_iff ξ w).1 h), fun x hx hx0 => ?_⟩
  have hx0' : (⟨x, hx⟩ : ξ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0' hw
  refine ⟨n, ?_⟩
  have : x / (w : K) ^ n = ((u : ξ) : K) := by
    have h2 : x = ((u : ξ) : K) * (w : K) ^ n := by
      have := congrArg Subtype.val hu; simpa using this
    rw [h2]; field_simp
  rw [this]; exact (isUnit_coe_iff ξ _).2 u.isUnit

theorem isBoundaryComponent_of_isDiscreteValuationRing {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} [IsDiscreteValuationRing ξ] (hgood : Desingularization.LogRegularModels.IsLogRegular π ξ)
    (hπ : π ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ) : IsBoundaryComponent π ξ := by
  obtain ⟨w, hw, hw0, hwu, hall⟩ := exists_generator_isUnit_div_pow (ξ := ξ)
  have hnr : Desingularization.LogRegularModels.nonUnits ξ ⊆ Desingularization.LogRegularModels.radical ξ {w} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨hx.1, 1, by rw [hx0, pow_one]; exact Submodule.zero_mem _⟩
    obtain ⟨n, hn⟩ := hall x hx.1 hx0
    have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero, div_one] at hn; exact hx.2 hn
    refine ⟨hx.1, 1, mem_spanIn_singleton_iff.2 ⟨x / w ^ n * w ^ (n - 1), mul_mem hn.1 (pow_mem hw _), ?_⟩⟩
    rw [pow_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    field_simp
  have hwm : w ∈ Desingularization.LogRegularModels.monomials π ξ := ⟨hw, hw0, hπ.trans hnr⟩
  refine ⟨⟨hgood, hnr.trans (radical_mono ?_)⟩, w, hwm, hwu, fun m hm => hall m hm.1 hm.2.1⟩
  rintro _ rfl; exact ⟨⟨hw, hwu⟩, hwm⟩

theorem mem_monomials_of_le (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hπ : Desingularization.LogRegularModels.IsCoherentIdeal V π)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ V) (hle : R ≤ ξ) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) : m ∈ Desingularization.LogRegularModels.monomials π ξ := by
  refine ⟨hle hm.1, hm.2.1, ?_⟩
  rw [hI.gen hV hπ hR hξ hle]
  exact spanIn_subset_radical ((hm.2.2).trans (radical_subset_of_le hle _))

theorem isOpenIn_self (hVr : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) : Desingularization.LogRegularModels.IsOpenSubspace V V :=
  ⟨subset_rfl, fun _ hR => hVr.pt hV hR⟩

theorem isIdealSheaf_pullback (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} (h : IsGoodModelOver X π₀ V) :
    Desingularization.LogRegularModels.IsCoherentIdeal V (Desingularization.LogRegularModels.pullback X π₀) :=
  (hI.pull_idl h.1 (isOpenIn_self hVr h.2.2.1) h.2.2.2.1 h.2.1).1

theorem isPoint_of_mem_variety (hVr : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, hA, hRA, _⟩ := hVr.pt hV hR; exact ⟨A, hA, hRA⟩

theorem exponent_nonneg_of_isUnit_div_zpow {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g x : K} {j : ℤ} (hg : IsMonomialGenerator π ξ g) (hx : x ∈ ξ)
    (h : Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ j)) : 0 ≤ j := by
  by_contra hj
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -((i : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
  have h0 := isMonomialGenerator_ne_zero hg
  apply hg.2.1
  refine isUnit_of_isUnit_pow hg.1.1 (Nat.succ_pos i) (isUnit_left_of_isUnit_mul (pow_mem hg.1.1 _) hx ?_)
  have : g ^ (i + 1) * x = x / g ^ (-((i : ℤ) + 1)) := by
    rw [zpow_neg, div_inv_eq_mul, mul_comm]; norm_cast
  rw [this]; exact h

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
