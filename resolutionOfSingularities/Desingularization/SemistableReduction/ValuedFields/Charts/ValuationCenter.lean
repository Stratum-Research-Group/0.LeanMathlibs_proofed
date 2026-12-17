import Desingularization.SemistableReduction.ValuedFields.Charts.ChartCoordinates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace ValuationSubringAdjoin

def valuationSubring : Subalgebra (valuationRing k w) Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := c.2

theorem adjoin_le_one {s : Set Ω}
    (hs : ∀ z ∈ s, w z ≤ 1) : ∀ f ∈ Algebra.adjoin (valuationRing k w) s, w f ≤ 1 :=
  fun _ hf => (Algebra.adjoin_le (S := valuationSubring (k := k)) hs) hf

theorem algebraMap_mem_of_le (A : Subalgebra (valuationRing k w) Ω) {c : k} (h : w (algebraMap k Ω c) ≤ 1) :
    algebraMap k Ω c ∈ A :=
  A.algebraMap_mem (⟨c, h⟩ : valuationRing k w)

theorem exists_denominator {A : Subalgebra (valuationRing k w) Ω} {r : Ω} (hr : r ∈ Algebra.adjoin k (A : Set Ω)) :
    ∃ c : k, c ≠ 0 ∧ w (algebraMap k Ω c) ≤ 1 ∧ algebraMap k Ω c * r ∈ A := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simp, by simpa using hx⟩
  | algebraMap x =>
    by_cases hx : w (algebraMap k Ω x) ≤ 1
    · exact ⟨1, one_ne_zero, by simp, by rw [map_one, one_mul]; exact algebraMap_mem_of_le A hx⟩
    · have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      refine ⟨x⁻¹, inv_ne_zero hx0, ?_, ?_⟩
      · rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hx))
      · rw [← map_mul, inv_mul_cancel₀ hx0, map_one]; exact one_mem _
  | add x y _ _ hx hy =>
    obtain ⟨c, hc0, hc1, hc⟩ := hx
    obtain ⟨d, hd0, hd1, hd⟩ := hy
    refine ⟨c * d, mul_ne_zero hc0 hd0, by rw [map_mul, map_mul]; exact mul_le_one' hc1 hd1, ?_⟩
    have e : algebraMap k Ω (c * d) * (x + y) =
        algebraMap k Ω d * (algebraMap k Ω c * x) + algebraMap k Ω c * (algebraMap k Ω d * y) := by
      rw [map_mul]; ring
    rw [e]; exact add_mem (mul_mem (algebraMap_mem_of_le A hd1) hc) (mul_mem (algebraMap_mem_of_le A hc1) hd)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc0, hc1, hc⟩ := hx
    obtain ⟨d, hd0, hd1, hd⟩ := hy
    refine ⟨c * d, mul_ne_zero hc0 hd0, by rw [map_mul, map_mul]; exact mul_le_one' hc1 hd1, ?_⟩
    have e : algebraMap k Ω (c * d) * (x * y) = (algebraMap k Ω c * x) * (algebraMap k Ω d * y) := by
      rw [map_mul]; ring
    rw [e]; exact mul_mem hc hd

theorem mem_adjoin_sub {A : Subalgebra (valuationRing k w) Ω} {f : Ω} :
    f ∈ IntermediateField.adjoin k (A : Set Ω) ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h := by
  constructor
  · intro hf
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
    obtain ⟨c, hc0, hc1, hc⟩ := exists_denominator hr
    obtain ⟨d, hd0, hd1, hd⟩ := exists_denominator ht
    have h1 : algebraMap k Ω c ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have h2 : algebraMap k Ω d ≠ 0 := (_root_.map_ne_zero _).2 hd0
    refine ⟨algebraMap k Ω d * (algebraMap k Ω c * r), mul_mem (algebraMap_mem_of_le A hd1) hc,
      algebraMap k Ω c * (algebraMap k Ω d * t), mul_mem (algebraMap_mem_of_le A hc1) hd, ?_⟩
    rw [show algebraMap k Ω d * (algebraMap k Ω c * r) = (algebraMap k Ω c * algebraMap k Ω d) * r by ring,
      show algebraMap k Ω c * (algebraMap k Ω d * t) = (algebraMap k Ω c * algebraMap k Ω d) * t by ring]
    exact (mul_div_mul_left _ _ (mul_ne_zero h1 h2)).symm
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin k _ hg) (IntermediateField.subset_adjoin k _ hh)

theorem isFractionRing_iff {A : Subalgebra (valuationRing k w) Ω} {K : IntermediateField k Ω} :
    (∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h) ↔ IntermediateField.adjoin k (A : Set Ω) = K := by
  constructor
  · intro h; ext f; rw [mem_adjoin_sub, h]
  · intro h f; rw [← h, mem_adjoin_sub]

theorem adjoin_algebraAdjoin (s : Set Ω) :
    IntermediateField.adjoin k (Algebra.adjoin (valuationRing k w) s : Set Ω) = IntermediateField.adjoin k s :=
  le_antisymm (IntermediateField.adjoin_le_iff.2 (Algebra.adjoin_le
      (S := (IntermediateField.adjoin k s).toSubalgebra.restrictScalars (valuationRing k w)) (IntermediateField.subset_adjoin k s)))
    (IntermediateField.adjoin.mono _ _ _ Algebra.subset_adjoin)

end ValuationSubringAdjoin
open Desingularization.SemistableReduction.RegularModels.LocalUniformization.ValuationSubringAdjoin

theorem mem_center {B : Subalgebra (valuationRing k w) Ω} {f : Ω} :
    f ∈ center w B ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := Iff.rfl

theorem coe_center (B : Subalgebra (valuationRing k w) Ω) : (center w B : Set Ω) = valuationCenter w B := rfl

theorem le_center (B : Subalgebra (valuationRing k w) Ω) : B ≤ center w B := fun f hf => ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem center_mono {B B' : Subalgebra (valuationRing k w) Ω} (h : B ≤ B') : center w B ≤ center w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem center_center (B : Subalgebra (valuationRing k w) Ω) : center w (center w B) = center w B := by
  refine le_antisymm ?_ (le_center _)
  rintro _ ⟨_, ⟨a, ha, b, hb, hb1, rfl⟩, _, ⟨c, hc, d, hd, hd1, rfl⟩, h1, rfl⟩
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
  have hc1 : w c = 1 := by rw [map_div₀, hd1, div_one] at h1; exact h1
  refine ⟨a * d, mul_mem ha hd, b * c, mul_mem hb hc, by simp [hb1, hc1], ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc1
  field_simp

theorem center_le_center {B B' : Subalgebra (valuationRing k w) Ω} (h : B ≤ center w B') : center w B ≤ center w B' :=
  (center_mono h).trans (center_center B').le

theorem center_sup_center (B B' : Subalgebra (valuationRing k w) Ω) : center w (center w B ⊔ B') = center w (B ⊔ B') :=
  le_antisymm (center_le_center (sup_le (center_mono le_sup_left) (le_sup_right.trans (le_center _))))
    (center_mono (sup_le_sup_right (le_center B) _))

theorem inv_mem_center {B : Subalgebra (valuationRing k w) Ω} {e : Ω} (he : e ∈ center w B) (h1 : w e = 1) : e⁻¹ ∈ center w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem center_le_one {B : Subalgebra (valuationRing k w) Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ center w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩; rw [map_div₀, h1, div_one]; exact hB g hg

theorem center_le_field {B : Subalgebra (valuationRing k w) Ω} {K : IntermediateField k Ω} (h : B ≤ K.toSubalgebra.restrictScalars (valuationRing k w)) :
    center w B ≤ K.toSubalgebra.restrictScalars (valuationRing k w) := by
  rintro _ ⟨g, hg, h', hh, _, rfl⟩; exact K.div_mem (h hg) (h hh)

theorem sup_adjoin_le_one {B : Subalgebra (valuationRing k w) Ω}
    (hB : ∀ f ∈ B, w f ≤ 1) {s : Set Ω} (hs : ∀ z ∈ s, w z ≤ 1) :
    ∀ f ∈ B ⊔ Algebra.adjoin (valuationRing k w) s, w f ≤ 1 := fun _ hf =>
  (sup_le (c := valuationSubring) (fun g hg => hB g hg) (Algebra.adjoin_le (S := valuationSubring) hs)) hf

theorem mem_sup_adjoin_singleton {B : Subalgebra (valuationRing k w) Ω} {θ f : Ω} :
    f ∈ B ⊔ Algebra.adjoin (valuationRing k w) {θ} ↔ ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ B) ∧ f = P.eval θ := by
  let S : Subalgebra (valuationRing k w) Ω :=
    { carrier := {f | ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ B) ∧ f = P.eval θ}
      mul_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        refine ⟨P * Q, fun n => ?_, by simp⟩
        rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
      add_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P + Q, fun n => by rw [coeff_add]; exact add_mem (hP n) (hQ n), by simp⟩
      algebraMap_mem' := fun c => ⟨C (algebraMap (valuationRing k w) Ω c), fun n => by
        rw [coeff_C]; split_ifs
        · exact B.algebraMap_mem c
        · exact zero_mem _, by simp⟩ }
  constructor
  · intro hf
    have hle : B ⊔ Algebra.adjoin (valuationRing k w) {θ} ≤ S := sup_le
      (fun b hb => ⟨C b, fun n => by rw [coeff_C]; split_ifs; exacts [hb, zero_mem _], by simp⟩)
      (Algebra.adjoin_le (by
        rintro _ rfl
        exact ⟨X, fun n => by rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _], by simp⟩))
    exact hle hf
  · rintro ⟨P, hP, rfl⟩
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem ((le_sup_left : B ≤ _) (hP i))
      (pow_mem ((le_sup_right : Algebra.adjoin (valuationRing k w) {θ} ≤ _) (Algebra.subset_adjoin rfl)) _)

theorem IsAffine.le {K : IntermediateField k Ω} {A : Subalgebra (valuationRing k w) Ω} (h : IsAffine w K A) :
    A ≤ K.toSubalgebra.restrictScalars (valuationRing k w) :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

theorem IsAffine.essFiniteType {K : IntermediateField k Ω} {A : Subalgebra (valuationRing k w) Ω} (h : IsAffine w K A) :
    Algebra.EssFiniteType k K := by
  rw [IntermediateField.essFiniteType_iff]
  obtain ⟨t, ht⟩ := h.1
  refine ⟨t, ?_⟩
  rw [← adjoin_algebraAdjoin (w := w), ht]
  exact isFractionRing_iff.1 h.2.2

theorem IsAffine.sup_adjoin {K : IntermediateField k Ω}
    {A : Subalgebra (valuationRing k w) Ω} (h : IsAffine w K A) (s : Finset Ω) (hs : ∀ z ∈ s, w z ≤ 1) :
    IsAffine w (K ⊔ IntermediateField.adjoin k (s : Set Ω)) (A ⊔ Algebra.adjoin (valuationRing k w) (s : Set Ω)) := by
  refine ⟨h.1.sup (Subalgebra.fg_adjoin_finset s), sup_adjoin_le_one h.2.1 hs, isFractionRing_iff.2 ?_⟩
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    change A ⊔ Algebra.adjoin (valuationRing k w) (s : Set Ω) ≤
      (K ⊔ IntermediateField.adjoin k (s : Set Ω)).toSubalgebra.restrictScalars (valuationRing k w)
    refine sup_le (fun x hx => (le_sup_left : K ≤ _) (h.le hx)) (Algebra.adjoin_le fun x hx => ?_)
    exact (le_sup_right : IntermediateField.adjoin k (s : Set Ω) ≤ _) (IntermediateField.subset_adjoin k _ hx)
  · refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨g, hg, g', hg', rfl⟩ := (h.2.2 x).1 hx
      exact div_mem (IntermediateField.subset_adjoin k _ ((le_sup_left : A ≤ _) hg))
        (IntermediateField.subset_adjoin k _ ((le_sup_left : A ≤ _) hg'))
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin k _ ((le_sup_right : Algebra.adjoin (valuationRing k w) (s : Set Ω) ≤ _)
        (Algebra.subset_adjoin hx))

theorem exists_isAffine (K : IntermediateField k Ω)
    (hK : Algebra.EssFiniteType k K) (s : Finset Ω) (hs : ∀ z ∈ s, z ∈ K ∧ w z ≤ 1) :
    ∃ A, IsAffine w K A ∧ ∀ z ∈ s, z ∈ A := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.1 hK
  let g' : Ω → Ω := fun z => if w z ≤ 1 then z else z⁻¹
  have hg' : ∀ z, w (g' z) ≤ 1 := by
    intro z; by_cases hz : w z ≤ 1
    · simp only [g', if_pos hz]; exact hz
    · simp only [g', if_neg hz, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz))
  refine ⟨Algebra.adjoin (valuationRing k w) ((t.image g' ∪ s : Finset Ω) : Set Ω),
    ⟨Subalgebra.fg_adjoin_finset _, adjoin_le_one ?_, isFractionRing_iff.2 ?_⟩,
    fun z hz => Algebra.subset_adjoin (by simp [hz])⟩
  · intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨y, _, rfl⟩ | hz
    · exact hg' y
    · exact (hs z hz).2
  rw [adjoin_algebraAdjoin (w := w)]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨y, hy, rfl⟩ | hz
    · have hyK : y ∈ K := ht ▸ IntermediateField.subset_adjoin k _ hy
      show g' y ∈ K
      by_cases hy1 : w y ≤ 1
      · simp only [g', if_pos hy1]; exact hyK
      · simp only [g', if_neg hy1]; exact K.inv_mem hyK
    · exact (hs z hz).1
  · rw [← ht, IntermediateField.adjoin_le_iff]
    intro y hy
    have hmem : g' y ∈ IntermediateField.adjoin k ((t.image g' ∪ s : Finset Ω) : Set Ω) :=
      IntermediateField.subset_adjoin k _ (by simp only [Finset.coe_union, Finset.coe_image,
        Set.mem_union, Set.mem_image, Finset.mem_coe]; exact Or.inl ⟨y, hy, rfl⟩)
    by_cases hy1 : w y ≤ 1
    · simp only [g', if_pos hy1] at hmem; exact hmem
    · simp only [g', if_neg hy1] at hmem; simpa using inv_mem hmem

section
variable {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem initialIdeal.zero : initialIdeal R z 0 := ⟨0, fun _ => zero_mem _, by simp⟩

theorem initialIdeal.of_mem_generators (i : ι) : initialIdeal R z (z i) := by
  classical
  refine ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

theorem initialIdeal.add (hf : initialIdeal R z f) (hg : initialIdeal R z g) : initialIdeal R z (f + g) := by
  obtain ⟨a, ha, rfl⟩ := hf; obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨a + b, fun i => add_mem (ha i) (hb i), by simp [add_mul, Finset.sum_add_distrib]⟩

theorem initialIdeal.sub (hf : initialIdeal R z f) (hg : initialIdeal R z g) : initialIdeal R z (f - g) := by
  obtain ⟨a, ha, rfl⟩ := hf; obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨a - b, fun i => sub_mem (ha i) (hb i), by simp [sub_mul, Finset.sum_sub_distrib]⟩

theorem initialIdeal.mul_left (hg : g ∈ R) (hf : initialIdeal R z f) : initialIdeal R z (g * f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact ⟨fun i => g * a i, fun i => mul_mem hg (ha i), by simp [Finset.mul_sum, mul_assoc]⟩

theorem initialIdeal.mono (h : R ≤ R') (hf : initialIdeal R z f) : initialIdeal R' z f := by
  obtain ⟨a, ha, rfl⟩ := hf; exact ⟨a, fun i => h (ha i), rfl⟩

theorem initialIdeal.valuation_lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : initialIdeal R z f) : w f < 1 := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul]
  calc w (a i) * w (z i) ≤ 1 * w (z i) := mul_le_mul_of_nonneg_right (hR _ (ha i)) (by positivity)
    _ < 1 := by rw [one_mul]; exact hz i

end

section
variable {ι : Type} [Fintype ι] {u : ι → Ω}

theorem monomial_ne_zero (hu : ∀ i, u i ≠ 0) (a : ι → ℤ) : monomial u a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu i)

theorem monomial_zero : monomial u 0 = 1 := by simp [monomial]

theorem monomial_add (hu : ∀ i, u i ≠ 0) (a b : ι → ℤ) : monomial u (a + b) = monomial u a * monomial u b := by
  simp only [monomial, Pi.add_apply, zpow_add₀ (hu _), Finset.prod_mul_distrib]

theorem monomial_neg (a : ι → ℤ) : monomial u (-a) = (monomial u a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

theorem monomial_zsmul (n : ℤ) (a : ι → ℤ) : monomial u (n • a) = monomial u a ^ n := by
  simp only [monomial, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul]

theorem monomial_single [DecidableEq ι] (i : ι) : monomial u (Pi.single i 1) = u i := by
  simp [monomial, Pi.single_apply]

end

end Desingularization.SemistableReduction.RegularModels.LocalUniformization
