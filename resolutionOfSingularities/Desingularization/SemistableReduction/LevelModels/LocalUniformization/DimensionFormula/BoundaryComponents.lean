import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_span_iff_mem_submoduleSpan {R : Subalgebra vk.integer K} {T : Set K} {x : K} : x ∈ span R T ↔ x ∈ Submodule.span R T := Iff.rfl

theorem span_subset_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span R T ⊆ span S T := by
  intro x hx
  rw [mem_span_iff_mem_submoduleSpan] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : r • x = (⟨r, h r.2⟩ : S) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem subset_span (R : Subalgebra vk.integer K) (T : Set K) : T ⊆ span R T := fun _ h => Submodule.subset_span h

theorem mem_span_singleton {R : Subalgebra vk.integer K} {m x : K} : x ∈ span R {m} ↔ ∃ r ∈ R, x = r * m := by
  rw [mem_span_iff_mem_submoduleSpan, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

noncomputable def radicalIdealOfSpan (R : Subalgebra vk.integer K) (T : Set K) : Ideal R :=
  Ideal.radical (Submodule.comap (Algebra.linearMap R K) (Submodule.span R T))

theorem mem_radical_iff_radicalIdealOfSpan {R : Subalgebra vk.integer K} {T : Set K} {f : K} :
    f ∈ radical R T ↔ ∃ x : R, x ∈ radicalIdealOfSpan R T ∧ (x : K) = f := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨⟨f, hf⟩, ⟨n, by rw [mem_span_iff_mem_submoduleSpan] at hn; simpa [Submodule.mem_comap] using hn⟩, rfl⟩
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    exact ⟨x.2, n, by rw [mem_span_iff_mem_submoduleSpan]; simpa [Submodule.mem_comap] using hn⟩

theorem span_subset_radical {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ radical R T) : span R S ⊆ radical R T := by
  have hN : S ⊆ (Submodule.map (Algebra.linearMap R K) (radicalIdealOfSpan R T) : Set K) := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := mem_radical_iff_radicalIdealOfSpan.1 (h hf)
    exact ⟨x, hx, rfl⟩
  intro f hf
  have := Submodule.span_le.2 hN hf
  obtain ⟨x, hx, rfl⟩ := this
  exact mem_radical_iff_radicalIdealOfSpan.2 ⟨x, hx, rfl⟩

theorem radical_subset_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : radical R T ⊆ radical S T := by
  rintro f ⟨hf, n, hn⟩; exact ⟨h hf, n, span_subset_of_le h T hn⟩

theorem radical_mono {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ T') : radical R T ⊆ radical R T' := by
  rintro f ⟨hf, n, hn⟩; exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_radical {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) : T ⊆ radical R T :=
  fun f hf => ⟨hT hf, 1, by rw [pow_one]; exact subset_span R T hf⟩

theorem isUnitIn_of_mem_radical_singleton {R : Subalgebra vk.integer K} {m f : K} (hm : m ∈ R) (hf : f ∈ radical R {m}) (hu : IsUnitIn R f) : IsUnitIn R m := by
  obtain ⟨_, n, hn⟩ := hf
  obtain ⟨r, hr, hr'⟩ := mem_span_singleton.1 hn
  exact isUnitIn_right_of_isUnitIn_mul hr hm (by rw [← hr']; exact isUnitIn_pow hu n)

theorem radical_singleton_subset_nonunitsIn {R : Subalgebra vk.integer K} {m : K} (hm : m ∈ nonunitsIn R) : radical R {m} ⊆ nonunitsIn R :=
  fun f hf => ⟨hf.1, fun hu => hm.2 (isUnitIn_of_mem_radical_singleton hm.1 hf hu)⟩

theorem isUnitIn_of_isUnitIn_pow {R : Subalgebra vk.integer K} {x : K} (hx : x ∈ R) {n : ℕ} (hn : 0 < n) (h : IsUnitIn R (x ^ n)) : IsUnitIn R x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isUnitIn_left_of_isUnitIn_mul hx (pow_mem hx m) (by rw [← pow_succ']; exact h)

theorem isUnitIn_coe_iff (R : Subalgebra vk.integer K) (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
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

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem mem_nonunitsIn_of_isMonomialGenerator {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} {g : K} (hg : IsMonomialGenerator π ξ g) : g ∈ nonunitsIn ξ := ⟨hg.1.1, hg.2.1⟩

theorem subset_nonunitsIn_of_isBoundaryComponent {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} (hc : IsBoundaryComponent π ξ) : π ξ ⊆ nonunitsIn ξ := by
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
  exact fun f hf => radical_singleton_subset_nonunitsIn (mem_nonunitsIn_of_isMonomialGenerator hg) (hg.1.2.2 hf)

theorem not_isUnitIn_of_le_of_not_isUnitIn_generator {π : IdealSheaf vk K} {ξ ξ' : Subalgebra vk.integer K} {g m : K} (hg : IsMonomialGenerator π ξ g) (hm : m ∈ monomials π ξ)
    (hmu : ¬ IsUnitIn ξ m) (hle : ξ ≤ ξ') (hg' : ¬ IsUnitIn ξ' g) : ¬ IsUnitIn ξ' m := by
  intro hu
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero, div_one] at hn; exact hmu hn
  have h0 := ne_zero_of_isMonomialGenerator hg
  apply hg'
  refine isUnitIn_of_isUnitIn_pow (hle hg.1.1) (Nat.pos_of_ne_zero hn0) ?_
  have : g ^ n = m / (m / g ^ n) := by
    have hm0 := ne_zero_of_mem_monomials hm
    field_simp
  rw [this]; exact isUnitIn_div hu (isUnitIn_of_le hle hn)

theorem eq_of_mem_spec_of_not_isUnitIn_generator (hB : SpecLocalizationProperties vk) {π : IdealSheaf vk K} {ξ ξ' : Subalgebra vk.integer K} {g : K} (hloc : IsLocalSubalgebra ξ)
    (hc : IsBoundaryComponent π ξ) (hg : IsMonomialGenerator π ξ g) (h' : ξ' ∈ spec ξ) (hg' : ¬ IsUnitIn ξ' g) : ξ' = ξ := by
  obtain ⟨hloc', hle, _⟩ := hB.spec_iff.1 h'
  have hT : nonunitsIn ξ ∩ monomials π ξ ⊆ nonunitsIn ξ' := fun m hm => ⟨hle hm.2.1, not_isUnitIn_of_le_of_not_isUnitIn_generator hg hm.2 hm.1.2 hle hg'⟩
  have hdom : Dominates ξ' ξ := by
    refine ⟨hle, fun x hx => ⟨hle hx.1, fun hu => ?_⟩⟩
    obtain ⟨_, n, hn⟩ := hc.1.2 hx
    have h1 : x ^ n ∈ nonunitsIn ξ' := by
      rw [← hB.nonU_add hloc']
      exact Submodule.span_mono hT (span_subset_of_le hle _ hn)
    exact h1.2 (isUnitIn_pow hu n)
  exact (hB.centre hloc' hle).unique ⟨h', dominates_refl ξ'⟩ ⟨hB.self hloc, hdom⟩

theorem exists_uniformizer_of_isDiscreteValuationRing {ξ : Subalgebra vk.integer K} [IsDiscreteValuationRing ξ] :
    ∃ w : K, w ∈ ξ ∧ w ≠ 0 ∧ ¬ IsUnitIn ξ w ∧ ∀ x ∈ ξ, x ≠ 0 → ∃ n : ℕ, IsUnitIn ξ (x / w ^ n) := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hw0 : (w : K) ≠ 0 := fun h => hw.ne_zero (Subtype.ext h)
  refine ⟨w, w.2, hw0, fun h => hw.not_isUnit ((isUnitIn_coe_iff ξ w).1 h), fun x hx hx0 => ?_⟩
  have hx0' : (⟨x, hx⟩ : ξ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0' hw
  refine ⟨n, ?_⟩
  have : x / (w : K) ^ n = ((u : ξ) : K) := by
    have h2 : x = ((u : ξ) : K) * (w : K) ^ n := by
      have := congrArg Subtype.val hu; simpa using this
    rw [h2]; field_simp
  rw [this]; exact (isUnitIn_coe_iff ξ _).2 u.isUnit

theorem isBoundaryComponent_of_isDiscreteValuationRing {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} [IsDiscreteValuationRing ξ] (hgood : HasLogCoordinates π ξ)
    (hπ : π ξ ⊆ nonunitsIn ξ) : IsBoundaryComponent π ξ := by
  obtain ⟨w, hw, hw0, hwu, hall⟩ := exists_uniformizer_of_isDiscreteValuationRing (ξ := ξ)
  have hnr : nonunitsIn ξ ⊆ radical ξ {w} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact ⟨hx.1, 1, by rw [hx0, pow_one]; exact Submodule.zero_mem _⟩
    obtain ⟨n, hn⟩ := hall x hx.1 hx0
    have hn0 : n ≠ 0 := by rintro rfl; rw [pow_zero, div_one] at hn; exact hx.2 hn
    refine ⟨hx.1, 1, mem_span_singleton.2 ⟨x / w ^ n * w ^ (n - 1), mul_mem hn.1 (pow_mem hw _), ?_⟩⟩
    rw [pow_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)]
    field_simp
  have hwm : w ∈ monomials π ξ := ⟨hw, hw0, hπ.trans hnr⟩
  refine ⟨⟨hgood, hnr.trans (radical_mono ?_)⟩, w, hwm, hwu, fun m hm => hall m hm.1 hm.2.1⟩
  rintro _ rfl; exact ⟨⟨hw, hwu⟩, hwm⟩

theorem mem_monomials_of_le (hI : IdealSheafProperties vk) {V : ModelSpace vk K} {π : IdealSheaf vk K} (hV : IsSeparatedVariety V) (hπ : IsCoherentIdealSheaf V π)
    {R ξ : Subalgebra vk.integer K} (hR : R ∈ V) (hξ : ξ ∈ V) (hle : R ≤ ξ) {m : K} (hm : m ∈ monomials π R) : m ∈ monomials π ξ := by
  refine ⟨hle hm.1, hm.2.1, ?_⟩
  rw [hI.gen hV hπ hR hξ hle]
  exact span_subset_radical ((hm.2.2).trans (radical_subset_of_le hle _))

theorem isOpenSubspace_self (hVr : VarietyProperties vk) {V : ModelSpace vk K} (hV : IsSeparatedVariety V) : IsOpenSubspace V V :=
  ⟨subset_rfl, fun _ hR => hVr.pt hV hR⟩

theorem isCoherentIdealSheaf_pullback (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (h : IsGoodModel X π₀ V) :
    IsCoherentIdealSheaf V (pullback X π₀) :=
  (hI.pull_idl h.1 (isOpenSubspace_self hVr h.2.2.1) h.2.2.2.1 h.2.1).1

theorem isPoint_of_mem_of_isSeparatedVariety (hVr : VarietyProperties vk) {V : ModelSpace vk K} (hV : IsSeparatedVariety V) {R : Subalgebra vk.integer K} (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, hA, hRA, _⟩ := hVr.pt hV hR; exact ⟨A, hA, hRA⟩

theorem nonneg_of_isUnitIn_div_zpow {π : IdealSheaf vk K} {ξ : Subalgebra vk.integer K} {g x : K} {j : ℤ} (hg : IsMonomialGenerator π ξ g) (hx : x ∈ ξ)
    (h : IsUnitIn ξ (x / g ^ j)) : 0 ≤ j := by
  by_contra hj
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -((i : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
  have h0 := ne_zero_of_isMonomialGenerator hg
  apply hg.2.1
  refine isUnitIn_of_isUnitIn_pow hg.1.1 (Nat.succ_pos i) (isUnitIn_left_of_isUnitIn_mul (pow_mem hg.1.1 _) hx ?_)
  have : g ^ (i + 1) * x = x / g ^ (-((i : ℤ) + 1)) := by
    rw [zpow_neg, div_inv_eq_mul, mul_comm]; norm_cast
  rw [this]; exact h

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators
