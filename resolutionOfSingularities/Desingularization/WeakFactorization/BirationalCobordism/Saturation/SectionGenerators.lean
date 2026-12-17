import Desingularization.WeakFactorization.BirationalCobordism.Saturation.LyingOver
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.BirationalCobordism.Saturation
universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem sg_isUnitIn_of_mul_inv {R : Subalgebra k L} {a u : L} (ha : a ∈ R) (hu0 : u ≠ 0)
    (hui : u⁻¹ ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * u⁻¹)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  obtain ⟨-, h0, hinv⟩ := h
  have e : a⁻¹ = (a * u⁻¹)⁻¹ * u⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_comm u a⁻¹, mul_inv_cancel_right₀ hu0]
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨ha, left_ne_zero_of_mul h0, e ▸ mul_mem hinv hui⟩

private theorem sg_not_isUnitIn_add {R : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : L}
    (ha : a ∈ R) (hb : b ∈ R) (ha' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R a)
    (hb' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (a + b) := by
  rintro ⟨-, hu0, hui⟩
  have e : b * (a + b)⁻¹ = 1 - a * (a + b)⁻¹ := by
    rw [eq_sub_iff_add_eq, ← add_mul, add_comm b a, mul_inv_cancel₀ hu0]
  rcases hR _ (mul_mem ha hui) with h | h
  · exact ha' (sg_isUnitIn_of_mul_inv ha hu0 hui h)
  · rw [← e] at h
    exact hb' (sg_isUnitIn_of_mul_inv hb hu0 hui h)

private theorem sg_not_isUnitIn_mul {R : Subalgebra k L} {r m : L} (hr : r ∈ R) (hm : m ∈ R)
    (hm' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R m) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (r * m) := by
  rintro ⟨-, h0, hinv⟩
  apply hm'
  have hr0 : r ≠ 0 := left_ne_zero_of_mul h0
  have e : m⁻¹ = r * (r * m)⁻¹ := by
    rw [mul_inv_rev, mul_comm m⁻¹ r⁻¹, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨hm, right_ne_zero_of_mul h0, e ▸ mul_mem hr hinv⟩

private theorem sg_isLocalRing_toSubring {R : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    IsLocalRing R.toSubring := by
  have key : ∀ y : L, y ≠ 0 → y⁻¹ ∈ R → ∀ hy : y ∈ R.toSubring, IsUnit (⟨y, hy⟩ : R.toSubring) := by
    intro y hy0 hyi hy
    refine IsUnit.of_mul_eq_one (⟨y⁻¹, hyi⟩ : R.toSubring) ?_
    ext
    simp [hy0]
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hR a a.2 with ⟨-, h0, hi⟩ | ⟨-, h0, hi⟩
  · exact Or.inl (key _ h0 hi a.2)
  · right
    have h1 : (1 - a : R.toSubring) = ⟨1 - (a : L), (1 - a).2⟩ := rfl
    rw [h1]
    exact key _ h0 hi _

private theorem sg_exists_valuationSubring {R : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    ∃ B : ValuationSubring L, (∀ x ∈ R, x ∈ B) ∧
      ∀ x ∈ R, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x → x ≠ 0 → x⁻¹ ∉ B := by
  letI := sg_isLocalRing_toSubring hR
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (⟨R.toSubring⟩ : LocalSubring L)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hB
  refine ⟨B, fun x hx => hle hx, fun x hx hnu hx0 hxi => hnu ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨x, hx⟩) := by
    have hmul : Subring.inclusion hle ⟨x, hx⟩ * ⟨x⁻¹, hxi⟩ = 1 := by
      apply Subtype.ext
      simp [hx0]
    exact IsUnit.of_mul_eq_one _ hmul
  obtain ⟨v, hv⟩ := isUnit_of_map_unit (Subring.inclusion hle) _ hu
  have h1 : x * (((v⁻¹ : (R.toSubring)ˣ) : R.toSubring) : L) = 1 := by
    have := congrArg Subtype.val v.mul_inv
    rw [hv] at this
    simpa using this
  have h2 : (((v⁻¹ : (R.toSubring)ˣ) : R.toSubring) : L) = x⁻¹ := eq_inv_of_mul_eq_one_right h1
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨hx, hx0, h2 ▸ ((v⁻¹ : (R.toSubring)ˣ) : R.toSubring).2⟩

private theorem sg_eq_of_liesOver (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ Y) (h₂ : R₂ ∈ Y) (o₁ : LiesOver i R R₁) (o₂ : LiesOver i R R₂) :
    R₁ = R₂ := by
  obtain ⟨B, hRB, hnu⟩ := sg_exists_valuationSubring hR
  let B' : Subalgebra k L := { B.toSubring with algebraMap_mem' := fun c => hRB _ (R.algebraMap_mem c) }
  have dom : ∀ R₀ : Subalgebra k K, LiesOver i R R₀ →
      _root_.Desingularization.LogRegularModels.Dominates (B'.comap i) R₀ := by
    intro R₀ o
    obtain ⟨hle, hnon⟩ := o
    have hmem : ∀ x ∈ R₀, i x ∈ R := fun x hx => hle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
    unfold _root_.Desingularization.LogRegularModels.Dominates
    refine ⟨fun x hx => hRB _ (hmem x hx), ?_⟩
    rintro x ⟨hx, hxu⟩
    unfold _root_.Desingularization.LogRegularModels.nonUnits
    refine ⟨hRB _ (hmem x hx), ?_⟩
    rintro ⟨-, hx0, hxi⟩
    have hix : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R₀.map i) := by
      unfold _root_.Desingularization.LogRegularModels.nonUnits
      refine ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨-, -, hinv⟩
      obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hinv
      have hyx' : y = x⁻¹ := (i : K →+* L).injective (by rw [map_inv₀]; exact hyx)
      apply hxu
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn
      exact ⟨hx, hx0, hyx' ▸ hy⟩
    obtain ⟨hR', hnotunit⟩ := hnon hix
    exact hnu _ hR' hnotunit ((map_ne_zero i).2 hx0) (by rw [← map_inv₀]; exact hxi)
  refine hY.2 R₁ h₁ R₂ h₂ (B'.comap i) (fun x => ?_) (dom R₁ o₁) (dom R₂ o₂)
  rcases B.mem_or_inv_mem (i x) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [Subalgebra.mem_comap, map_inv₀]; exact h)

theorem exists_prod_eq_mul_pow {R : Subalgebra k L} {G : L} {d : ℕ} (f : Fin d → L) (hf : ∀ l, f l ∈ _root_.Desingularization.LogRegularModels.spanIn R {G}) :
    ∃ r ∈ R, ∏ l, f l = r * G ^ d := by
  choose r hr hfr using fun l => (mem_span_singleton_iff (R := R)).1 (hf l)
  refine ⟨∏ l, r l, Subalgebra.prod_mem _ (fun l _ => hr l), ?_⟩
  rw [Finset.prod_congr rfl (fun l _ => hfr l), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem pow_mem_sections_weightedPower {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n a d : ℕ} (ha : a ≤ n) {g : K}
    (hg : g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (E a)) : g ^ d ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d (a * d)) := by
  obtain ⟨hgV, hgR⟩ := hg
  refine ⟨pow_mem hgV d, fun R hR => ?_⟩
  unfold coefficientPower _root_.Desingularization.LogRegularModels.spanIn
  refine Submodule.subset_span ⟨fun _ => a, fun _ => ha, ?_, fun _ => g, fun _ => hgR R hR, ?_⟩
  · simp [mul_comm]
  · simp

theorem map_mul_pow_mem_homogenizedIdeal (i : K →ₐ[k] L) (z : L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} {V : Subalgebra k K}
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {R : Subalgebra k L} {RV : Subalgebra k K} (hRV : RV ∈ _root_.Desingularization.LogRegularModels.spec V) (hOV : LiesOver i R RV)
    {a : ℕ} (ha : a ≤ n) {g : K} (hg : g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (E a)) :
    i g * z ^ a ∈ extendedIdeal i z Y E n R := by
  obtain ⟨-, hgR⟩ := hg
  unfold extendedIdeal _root_.Desingularization.LogRegularModels.spanIn
  refine Submodule.subset_span ⟨a, ha, RV, hVY hRV, hOV, g, hgR RV hRV, ?_⟩
  simp

end

variable (k : Type u) [Field k]

theorem exists_section_generator_of_mem_weights {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hE : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (E a))
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y)
    {R : Subalgebra k L} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {RV : Subalgebra k K} (hRV : RV ∈ _root_.Desingularization.LogRegularModels.spec V)
    (hOV : LiesOver F.embedding R RV) {a : ℕ} (ha : a ∈ weightSet F.embedding F.gradingElement Y E n R) :
    ∃ g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (E a), g ≠ 0 ∧ extendedIdeal F.embedding F.gradingElement Y E n R = _root_.Desingularization.LogRegularModels.spanIn R {F.embedding g * F.gradingElement ^ a} := by
  obtain ⟨ha_le, R₀, hR₀, hov₀, g₀, hg₀, hg₀0, hspan⟩ := ha
  have hR₀V : R₀ = RV := sg_eq_of_liesOver F.embedding hY hRl hR₀ (hVY hRV) hov₀ hOV
  rw [hR₀V] at hg₀
  obtain ⟨S, -, hSV, -, hES⟩ := hE a V hV hVY
  have hx0 : F.embedding g₀ * F.gradingElement ^ a ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).2 hg₀0) (pow_ne_zero _ (parameter_ne_zero F))
  have hSsec : ∀ s ∈ S, s ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (E a) := by
    intro s hs
    refine ⟨hSV hs, fun R' hR' => ?_⟩
    rw [hES R' hR']
    exact Submodule.subset_span hs
  have hRVR : ∀ c ∈ RV, F.embedding c ∈ R := by
    obtain ⟨hle, -⟩ := hOV
    exact fun c hc => hle (Subalgebra.mem_map.2 ⟨c, hc, rfl⟩)
  have key : ∃ s ∈ S, ∃ t, _root_.Desingularization.LogRegularModels.IsUnitIn R t ∧
      F.embedding s * F.gradingElement ^ a = t * (F.embedding g₀ * F.gradingElement ^ a) := by
    by_contra hcon
    have hgen : ∀ s ∈ S, ∃ m ∈ R, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R m ∧
        F.embedding s * F.gradingElement ^ a = m * (F.embedding g₀ * F.gradingElement ^ a) := by
      intro s hs
      have hmem := map_mul_pow_mem_homogenizedIdeal F.embedding F.gradingElement hVY hRV hOV ha_le (hSsec s hs)
      rw [hspan] at hmem
      obtain ⟨t, ht, hte⟩ := mem_span_singleton_iff.1 hmem
      exact ⟨t, ht, fun hu => hcon ⟨s, hs, t, hu, hte⟩, hte⟩
    have hall : ∀ y ∈ Submodule.span RV S, ∃ m ∈ R, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R m ∧
        F.embedding y * F.gradingElement ^ a = m * (F.embedding g₀ * F.gradingElement ^ a) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hgen y hy
      | zero =>
        refine ⟨0, R.zero_mem, fun h => ?_, by simp⟩
        obtain ⟨-, h0, -⟩ := h
        exact h0 rfl
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨m₁, hm₁, hn₁, e₁⟩ := h₁
        obtain ⟨m₂, hm₂, hn₂, e₂⟩ := h₂
        exact ⟨m₁ + m₂, add_mem hm₁ hm₂, sg_not_isUnitIn_add hRl hm₁ hm₂ hn₁ hn₂,
          by rw [map_add, add_mul, e₁, e₂, add_mul]⟩
      | smul c y _ h =>
        obtain ⟨m, hm, hn, e⟩ := h
        exact ⟨F.embedding c * m, mul_mem (hRVR c c.2) hm, sg_not_isUnitIn_mul (hRVR c c.2) hm hn,
          by rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, e, mul_assoc]⟩
    have hg₀' : g₀ ∈ Submodule.span RV S := by
      rw [hES RV hRV] at hg₀
      exact hg₀
    obtain ⟨m, -, hn, e⟩ := hall g₀ hg₀'
    have hm1 : m = 1 := by
      have h1 : (1 : L) * (F.embedding g₀ * F.gradingElement ^ a) =
          m * (F.embedding g₀ * F.gradingElement ^ a) := by
        rw [one_mul]
        exact e
      exact (mul_right_cancel₀ hx0 h1).symm
    apply hn
    rw [hm1]
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  obtain ⟨s, hs, t, ht, hst⟩ := key
  obtain ⟨htR, ht0, hti⟩ := ht
  refine ⟨s, hSsec s hs, ?_, ?_⟩
  · rintro rfl
    rw [map_zero, zero_mul] at hst
    exact mul_ne_zero ht0 hx0 hst.symm
  · rw [hspan, hst]
    ext y
    rw [mem_span_singleton_iff, mem_span_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r * t⁻¹, mul_mem hr hti, ?_⟩
      rw [mul_assoc, ← mul_assoc t⁻¹, inv_mul_cancel₀ ht0, one_mul]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r * t, mul_mem hr htR, by rw [mul_assoc]⟩

end Desingularization.WeakFactorization.BirationalCobordism.Saturation
