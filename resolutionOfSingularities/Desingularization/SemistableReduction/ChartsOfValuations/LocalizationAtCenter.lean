import Desingularization.SemistableReduction.ChartsOfValuations.ChartPredicates

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace IntegerSubalgebra

def integerSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : Subalgebra k Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hw c hc).le

theorem valuation_le_one_of_mem_adjoin (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {s : Set Ω}
    (hs : ∀ z ∈ s, w z ≤ 1) : ∀ f ∈ Algebra.adjoin k s, w f ≤ 1 :=
  fun _ hf => (Algebra.adjoin_le (S := integerSubalgebra hw) hs) hf

theorem mem_adjoin_iff_exists_div {A : Subalgebra k Ω} {f : Ω} :
    f ∈ IntermediateField.adjoin k (A : Set Ω) ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq]

theorem mem_iff_exists_div_iff_adjoin_eq {A : Subalgebra k Ω} {K : IntermediateField k Ω} :
    (∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h) ↔ IntermediateField.adjoin k (A : Set Ω) = K := by
  constructor
  · intro h; ext f; rw [mem_adjoin_iff_exists_div, h]
  · intro h f; rw [← h, mem_adjoin_iff_exists_div]

theorem intermediateFieldAdjoin_algebraAdjoin (s : Set Ω) :
    IntermediateField.adjoin k (Algebra.adjoin k s : Set Ω) = IntermediateField.adjoin k s :=
  le_antisymm (IntermediateField.adjoin_le_iff.2 (IntermediateField.algebra_adjoin_le_adjoin k s))
    (IntermediateField.adjoin.mono _ _ _ Algebra.subset_adjoin)

end IntegerSubalgebra
open Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra

theorem mem_localizationAtCenterSubalgebra {B : Subalgebra k Ω} {f : Ω} :
    f ∈ localizationAtCenterSubalgebra w B ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := Iff.rfl

theorem coe_localizationAtCenterSubalgebra (B : Subalgebra k Ω) : (localizationAtCenterSubalgebra w B : Set Ω) = localizationSetAtCenter w B := rfl

theorem le_localizationAtCenterSubalgebra (B : Subalgebra k Ω) : B ≤ localizationAtCenterSubalgebra w B :=
  fun f hf => ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem localizationAtCenterSubalgebra_mono {B B' : Subalgebra k Ω} (h : B ≤ B') : localizationAtCenterSubalgebra w B ≤ localizationAtCenterSubalgebra w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem localizationAtCenterSubalgebra_idem (B : Subalgebra k Ω) : localizationAtCenterSubalgebra w (localizationAtCenterSubalgebra w B) = localizationAtCenterSubalgebra w B := by
  refine le_antisymm ?_ (le_localizationAtCenterSubalgebra _)
  rintro _ ⟨_, ⟨a, ha, b, hb, hb1, rfl⟩, _, ⟨c, hc, d, hd, hd1, rfl⟩, h1, rfl⟩
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
  have hc1 : w c = 1 := by rw [map_div₀, hd1, div_one] at h1; exact h1
  refine ⟨a * d, mul_mem ha hd, b * c, mul_mem hb hc, by simp [hb1, hc1], ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc1
  field_simp

theorem localizationAtCenterSubalgebra_le_of_le {B B' : Subalgebra k Ω} (h : B ≤ localizationAtCenterSubalgebra w B') : localizationAtCenterSubalgebra w B ≤ localizationAtCenterSubalgebra w B' :=
  (localizationAtCenterSubalgebra_mono h).trans (localizationAtCenterSubalgebra_idem B').le

theorem localizationAtCenterSubalgebra_sup_left (B B' : Subalgebra k Ω) : localizationAtCenterSubalgebra w (localizationAtCenterSubalgebra w B ⊔ B') = localizationAtCenterSubalgebra w (B ⊔ B') :=
  le_antisymm (localizationAtCenterSubalgebra_le_of_le (sup_le (localizationAtCenterSubalgebra_mono le_sup_left) (le_sup_right.trans (le_localizationAtCenterSubalgebra _))))
    (localizationAtCenterSubalgebra_mono (sup_le_sup_right (le_localizationAtCenterSubalgebra B) _))

theorem inv_mem_localizationAtCenterSubalgebra {B : Subalgebra k Ω} {e : Ω} (he : e ∈ localizationAtCenterSubalgebra w B) (h1 : w e = 1) :
    e⁻¹ ∈ localizationAtCenterSubalgebra w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem valuation_le_one_of_mem_localizationAtCenterSubalgebra {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ localizationAtCenterSubalgebra w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩; rw [map_div₀, h1, div_one]; exact hB g hg

theorem localizationAtCenterSubalgebra_le_intermediateField {B : Subalgebra k Ω} {K : IntermediateField k Ω} (h : B ≤ K.toSubalgebra) :
    localizationAtCenterSubalgebra w B ≤ K.toSubalgebra := by
  rintro _ ⟨g, hg, h', hh, _, rfl⟩; exact K.div_mem (h hg) (h hh)

theorem valuation_le_one_of_mem_sup_adjoin (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {B : Subalgebra k Ω}
    (hB : ∀ f ∈ B, w f ≤ 1) {s : Set Ω} (hs : ∀ z ∈ s, w z ≤ 1) :
    ∀ f ∈ B ⊔ Algebra.adjoin k s, w f ≤ 1 := fun _ hf =>
  (sup_le (c := integerSubalgebra hw) (fun g hg => hB g hg) (Algebra.adjoin_le (S := integerSubalgebra hw) hs)) hf

theorem mem_sup_adjoin_singleton_iff {B : Subalgebra k Ω} {θ f : Ω} :
    f ∈ B ⊔ Algebra.adjoin k {θ} ↔ ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ B) ∧ f = P.eval θ := by
  let S : Subalgebra k Ω :=
    { carrier := {f | ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ B) ∧ f = P.eval θ}
      mul_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        refine ⟨P * Q, fun n => ?_, by simp⟩
        rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
      add_mem' := by
        rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P + Q, fun n => by rw [coeff_add]; exact add_mem (hP n) (hQ n), by simp⟩
      algebraMap_mem' := fun c => ⟨C (algebraMap k Ω c), fun n => by
        rw [coeff_C]; split_ifs
        · exact B.algebraMap_mem c
        · exact zero_mem _, by simp⟩ }
  constructor
  · intro hf
    have hle : B ⊔ Algebra.adjoin k {θ} ≤ S := sup_le
      (fun b hb => ⟨C b, fun n => by rw [coeff_C]; split_ifs; exacts [hb, zero_mem _], by simp⟩)
      (Algebra.adjoin_le (by
        rintro _ rfl
        exact ⟨X, fun n => by rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _], by simp⟩))
    exact hle hf
  · rintro ⟨P, hP, rfl⟩
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem ((le_sup_left : B ≤ _) (hP i))
      (pow_mem ((le_sup_right : Algebra.adjoin k {θ} ≤ _) (Algebra.subset_adjoin rfl)) _)

theorem IsAffineModel.le_toSubalgebra {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel w K A) :
    A ≤ K.toSubalgebra :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

theorem IsAffineModel.essFiniteType {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel w K A) :
    Algebra.EssFiniteType k K := by
  rw [IntermediateField.essFiniteType_iff]
  obtain ⟨t, ht⟩ := h.1
  refine ⟨t, ?_⟩
  rw [← intermediateFieldAdjoin_algebraAdjoin, ht]
  exact mem_iff_exists_div_iff_adjoin_eq.1 h.2.2

theorem IsAffineModel.sup_adjoin (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (h : IsAffineModel w K A) (s : Finset Ω) (hs : ∀ z ∈ s, w z ≤ 1) :
    IsAffineModel w (K ⊔ IntermediateField.adjoin k (s : Set Ω)) (A ⊔ Algebra.adjoin k (s : Set Ω)) := by
  refine ⟨h.1.sup (Subalgebra.fg_adjoin_finset s), valuation_le_one_of_mem_sup_adjoin hw h.2.1 hs, mem_iff_exists_div_iff_adjoin_eq.2 ?_⟩
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    change A ⊔ Algebra.adjoin k (s : Set Ω) ≤
      (K ⊔ IntermediateField.adjoin k (s : Set Ω)).toSubalgebra
    refine sup_le (fun x hx => (le_sup_left : K ≤ _) (h.le_toSubalgebra hx)) (Algebra.adjoin_le fun x hx => ?_)
    exact (le_sup_right : IntermediateField.adjoin k (s : Set Ω) ≤ _)
      (IntermediateField.subset_adjoin k _ hx)
  · refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨g, hg, g', hg', rfl⟩ := (h.2.2 x).1 hx
      exact div_mem (IntermediateField.subset_adjoin k _ ((le_sup_left : A ≤ _) hg))
        (IntermediateField.subset_adjoin k _ ((le_sup_left : A ≤ _) hg'))
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin k _ ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _)
        (Algebra.subset_adjoin hx))

theorem exists_isAffineModel_forall_mem (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (K : IntermediateField k Ω)
    (hK : Algebra.EssFiniteType k K) (s : Finset Ω) (hs : ∀ z ∈ s, z ∈ K ∧ w z ≤ 1) :
    ∃ A, IsAffineModel w K A ∧ ∀ z ∈ s, z ∈ A := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.1 hK
  let g' : Ω → Ω := fun z => if w z ≤ 1 then z else z⁻¹
  have hg' : ∀ z, w (g' z) ≤ 1 := by
    intro z; by_cases hz : w z ≤ 1
    · simp only [g', if_pos hz]; exact hz
    · simp only [g', if_neg hz, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz))
  refine ⟨Algebra.adjoin k ((t.image g' ∪ s : Finset Ω) : Set Ω),
    ⟨Subalgebra.fg_adjoin_finset _, valuation_le_one_of_mem_adjoin hw ?_, mem_iff_exists_div_iff_adjoin_eq.2 ?_⟩,
    fun z hz => Algebra.subset_adjoin (by simp [hz])⟩
  · intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hz
    rcases hz with ⟨y, _, rfl⟩ | hz
    · exact hg' y
    · exact (hs z hz).2
  rw [intermediateFieldAdjoin_algebraAdjoin]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe] at hz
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
variable {R R' : Subalgebra k Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem MemIdealSpan.zero : MemIdealSpan R z 0 := ⟨0, fun _ => zero_mem _, by simp⟩

theorem MemIdealSpan.self (i : ι) : MemIdealSpan R z (z i) := by
  classical
  refine ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

theorem MemIdealSpan.add (hf : MemIdealSpan R z f) (hg : MemIdealSpan R z g) : MemIdealSpan R z (f + g) := by
  obtain ⟨a, ha, rfl⟩ := hf; obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨a + b, fun i => add_mem (ha i) (hb i), by simp [add_mul, Finset.sum_add_distrib]⟩

theorem MemIdealSpan.sub (hf : MemIdealSpan R z f) (hg : MemIdealSpan R z g) : MemIdealSpan R z (f - g) := by
  obtain ⟨a, ha, rfl⟩ := hf; obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨a - b, fun i => sub_mem (ha i) (hb i), by simp [sub_mul, Finset.sum_sub_distrib]⟩

theorem MemIdealSpan.mul_left (hg : g ∈ R) (hf : MemIdealSpan R z f) : MemIdealSpan R z (g * f) := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact ⟨fun i => g * a i, fun i => mul_mem hg (ha i), by simp [Finset.mul_sum, mul_assoc]⟩

theorem MemIdealSpan.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, MemIdealSpan R z (F a)) :
    MemIdealSpan R z (∑ a ∈ s, F a) :=
  Finset.sum_induction F (MemIdealSpan R z) (fun _ _ => MemIdealSpan.add) MemIdealSpan.zero h

theorem MemIdealSpan.mono (h : R ≤ R') (hf : MemIdealSpan R z f) : MemIdealSpan R' z f := by
  obtain ⟨a, ha, rfl⟩ := hf; exact ⟨a, fun i => h (ha i), rfl⟩

theorem MemIdealSpan.trans {κ : Type} [Fintype κ] {z' : κ → Ω} (h : R ≤ R') (hz : ∀ i, MemIdealSpan R' z' (z i))
    (hf : MemIdealSpan R z f) : MemIdealSpan R' z' f := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact MemIdealSpan.sum _ fun i _ => MemIdealSpan.mul_left (h (ha i)) (hz i)

theorem MemIdealSpan.mem (hz : ∀ i, z i ∈ R) (hf : MemIdealSpan R z f) : f ∈ R := by
  obtain ⟨a, ha, rfl⟩ := hf; exact sum_mem fun i _ => mul_mem (ha i) (hz i)

theorem MemIdealSpan.valuation_lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : MemIdealSpan R z f) :
    w f < 1 := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul]
  calc w (a i) * w (z i) ≤ 1 * w (z i) :=
        mul_le_mul_of_nonneg_right (hR _ (ha i)) (by positivity)
    _ < 1 := by rw [one_mul]; exact hz i

theorem memIdealSpan_iff_mem_span (hz : ∀ i, z i ∈ R) (f : R) :
    MemIdealSpan R z f ↔ f ∈ Ideal.span (Set.range fun i => (⟨z i, hz i⟩ : R)) := by
  simp only [Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext (by simp [hf])⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i => (c i).2, by rw [← hc]; simp⟩

theorem memIdealSpan_sum_elim_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} : MemIdealSpan R (Sum.elim x y) f ↔
    ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
      f = ∑ i, a i * x i + ∑ j, b j * y j := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ Sum.inl, a ∘ Sum.inr, fun i => ha _, fun j => ha _,
      by rw [Fintype.sum_sum_type]; rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨Sum.elim a b, by rintro (i | j); exacts [ha i, hb j],
      by rw [Fintype.sum_sum_type]; simp⟩

end

section
variable {ι : Type} [Fintype ι] {u : ι → Ω}

theorem laurentMonomial_ne_zero (hu : ∀ i, u i ≠ 0) (a : ι → ℤ) : laurentMonomial u a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu i)

theorem laurentMonomial_zero : laurentMonomial u 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add (hu : ∀ i, u i ≠ 0) (a b : ι → ℤ) : laurentMonomial u (a + b) = laurentMonomial u a * laurentMonomial u b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hu _), Finset.prod_mul_distrib]

theorem laurentMonomial_neg (a : ι → ℤ) : laurentMonomial u (-a) = (laurentMonomial u a)⁻¹ := by
  simp [laurentMonomial, zpow_neg, Finset.prod_inv_distrib]

theorem laurentMonomial_zsmul (n : ℤ) (a : ι → ℤ) : laurentMonomial u (n • a) = laurentMonomial u a ^ n := by
  simp only [laurentMonomial, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul]

theorem laurentMonomial_single [DecidableEq ι] (i : ι) : laurentMonomial u (Pi.single i 1) = u i := by
  simp [laurentMonomial, Pi.single_apply]

theorem laurentMonomial_mem {R : Subalgebra k Ω} (hu : ∀ i, u i ∈ R) {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i) :
    laurentMonomial u a ∈ R := by
  refine prod_mem fun i _ => ?_
  rw [← Int.toNat_of_nonneg (ha i), zpow_natCast]
  exact pow_mem (hu i) _

end

end Desingularization.SemistableReduction.LocalMonomialization
