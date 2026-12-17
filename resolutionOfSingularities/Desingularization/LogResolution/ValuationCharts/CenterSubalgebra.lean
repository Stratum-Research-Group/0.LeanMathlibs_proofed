import Desingularization.LogResolution.ValuationCharts.ChartDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κg : Subfield Ω}

namespace AdjoinFractions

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

theorem forall_mem_iff_exists_div_iff_adjoin_eq {A : Subalgebra k Ω} {K : IntermediateField k Ω} :
    (∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h) ↔ IntermediateField.adjoin k (A : Set Ω) = K := by
  constructor
  · intro h; ext f; rw [mem_adjoin_iff_exists_div, h]
  · intro h f; rw [← h, mem_adjoin_iff_exists_div]

theorem intermediateField_adjoin_algebra_adjoin (s : Set Ω) :
    IntermediateField.adjoin k (Algebra.adjoin k s : Set Ω) = IntermediateField.adjoin k s :=
  le_antisymm (IntermediateField.adjoin_le_iff.2 (IntermediateField.algebra_adjoin_le_adjoin k s))
    (IntermediateField.adjoin.mono _ _ _ Algebra.subset_adjoin)

end AdjoinFractions
open Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

theorem mem_centerSubalgebra {B : Subalgebra k Ω} {f : Ω} :
    f ∈ centerSubalgebra w B ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := Iff.rfl
theorem coe_centerSubalgebra (B : Subalgebra k Ω) : (centerSubalgebra w B : Set Ω) = centerLocalization w B := rfl

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ centerSubalgebra w B := fun f hf => ⟨f, hf, 1, one_mem _, by simp, by simp⟩
theorem centerSubalgebra_mono {B B' : Subalgebra k Ω} (h : B ≤ B') : centerSubalgebra w B ≤ centerSubalgebra w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩
theorem centerSubalgebra_centerSubalgebra (B : Subalgebra k Ω) : centerSubalgebra w (centerSubalgebra w B) = centerSubalgebra w B := by
  refine le_antisymm ?_ (le_centerSubalgebra _)
  rintro _ ⟨_, ⟨a, ha, b, hb, hb1, rfl⟩, _, ⟨c, hc, d, hd, hd1, rfl⟩, h1, rfl⟩
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
  have hc1 : w c = 1 := by rw [map_div₀, hd1, div_one] at h1; exact h1
  refine ⟨a * d, mul_mem ha hd, b * c, mul_mem hb hc, by simp [hb1, hc1], ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc1
  field_simp
theorem centerSubalgebra_le_of_le_centerSubalgebra {B B' : Subalgebra k Ω} (h : B ≤ centerSubalgebra w B') : centerSubalgebra w B ≤ centerSubalgebra w B' :=
  (centerSubalgebra_mono h).trans (centerSubalgebra_centerSubalgebra B').le
theorem centerSubalgebra_sup_centerSubalgebra (B B' : Subalgebra k Ω) : centerSubalgebra w (centerSubalgebra w B ⊔ B') = centerSubalgebra w (B ⊔ B') :=
  le_antisymm (centerSubalgebra_le_of_le_centerSubalgebra (sup_le (centerSubalgebra_mono le_sup_left) (le_sup_right.trans (le_centerSubalgebra _))))
    (centerSubalgebra_mono (sup_le_sup_right (le_centerSubalgebra B) _))
theorem inv_mem_centerSubalgebra {B : Subalgebra k Ω} {e : Ω} (he : e ∈ centerSubalgebra w B) (h1 : w e = 1) : e⁻¹ ∈ centerSubalgebra w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩
theorem centerSubalgebra_le_one {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ centerSubalgebra w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩; rw [map_div₀, h1, div_one]; exact hB g hg
theorem centerSubalgebra_le_toSubalgebra {B : Subalgebra k Ω} {K : IntermediateField k Ω} (h : B ≤ K.toSubalgebra) :
    centerSubalgebra w B ≤ K.toSubalgebra := by
  rintro _ ⟨g, hg, h', hh, _, rfl⟩; exact K.div_mem (h hg) (h hh)
theorem sup_adjoin_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {B : Subalgebra k Ω}
    (hB : ∀ f ∈ B, w f ≤ 1) {s : Set Ω} (hs : ∀ z ∈ s, w z ≤ 1) :
    ∀ f ∈ B ⊔ Algebra.adjoin k s, w f ≤ 1 := fun _ hf =>
  (sup_le (c := integerSubalgebra hw) (fun g hg => hB g hg) (Algebra.adjoin_le (S := integerSubalgebra hw) hs)) hf

theorem IsAffineModel.le_toSubalgebra {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) : A ≤ K.toSubalgebra :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩
theorem IsAffineModel.exists_finset_eq_adjoin_union {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    ∃ S : Finset Ω, A = Algebra.adjoin k ((κg : Set Ω) ∪ ↑S) :=
  h.1.2.2
theorem IsAffineModel.ground_subset {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    ∀ c ∈ κg, c ∈ A :=
  h.1.1
theorem IsAffineModel.sup_adjoin (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) (s : Finset Ω) (hs : ∀ z ∈ s, w z ≤ 1) :
    IsAffineModel κg w (K ⊔ IntermediateField.adjoin k (s : Set Ω)) (A ⊔ Algebra.adjoin k (s : Set Ω)) := by
  classical
  obtain ⟨hκA, hF, S, hS⟩ := h.1
  refine ⟨⟨fun c hc => (le_sup_left : A ≤ _) (hκA c hc), hF, S ∪ s, ?_⟩,
    sup_adjoin_le_one hw h.2.1 hs, forall_mem_iff_exists_div_iff_adjoin_eq.2 ?_⟩
  · rw [hS, ← Algebra.adjoin_union, Finset.coe_union, Set.union_assoc]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    change A ⊔ Algebra.adjoin k (s : Set Ω) ≤ (K ⊔ IntermediateField.adjoin k (s : Set Ω)).toSubalgebra
    refine sup_le (fun x hx => (le_sup_left : K ≤ _) (h.le_toSubalgebra hx)) (Algebra.adjoin_le fun x hx => ?_)
    exact (le_sup_right : IntermediateField.adjoin k (s : Set Ω) ≤ _) (IntermediateField.subset_adjoin k _ hx)
  · refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨g, hg, g', hg', rfl⟩ := (h.2.2 x).1 hx
      exact div_mem (IntermediateField.subset_adjoin k _ ((le_sup_left : A ≤ _) hg))
        (IntermediateField.subset_adjoin k _ ((le_sup_left : A ≤ _) hg'))
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact IntermediateField.subset_adjoin k _ ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _)
        (Algebra.subset_adjoin hx))
theorem exists_isAffineModel (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (K : IntermediateField k Ω)
    (hκK : ∀ c ∈ κg, c ∈ K) (hκ1 : ∀ c ∈ κg, w c ≤ 1)
    (hκF : ∃ _ : ExpChar κg (ringExpChar Ω), (frobenius κg (ringExpChar Ω)).Finite)
    (hK : ∃ T : Finset Ω, (∀ z ∈ T, z ∈ K ∧ w z ≤ 1) ∧ ∀ f, f ∈ K ↔
      ∃ g ∈ Algebra.adjoin k ((κg : Set Ω) ∪ ↑T), ∃ h ∈ Algebra.adjoin k ((κg : Set Ω) ∪ ↑T), f = g / h)
    (s : Finset Ω) (hs : ∀ z ∈ s, z ∈ K ∧ w z ≤ 1) :
    ∃ A, IsAffineModel κg w K A ∧ ∀ z ∈ s, z ∈ A := by
  classical
  obtain ⟨T, hT, hTK⟩ := hK
  have hsub : ((κg : Set Ω) ∪ ↑T) ⊆ (κg : Set Ω) ∪ ↑(T ∪ s) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hz)
  have hAK : Algebra.adjoin k ((κg : Set Ω) ∪ ↑(T ∪ s)) ≤ K.toSubalgebra := by
    refine Algebra.adjoin_le fun z hz => ?_
    rcases hz with hz | hz
    · exact hκK z hz
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz
      rcases hz with hz | hz
      · exact (hT z hz).1
      · exact (hs z hz).1
  refine ⟨Algebra.adjoin k ((κg : Set Ω) ∪ ↑(T ∪ s)),
    ⟨⟨fun c hc => Algebra.subset_adjoin (Or.inl hc), hκF, T ∪ s, rfl⟩, valuation_le_one_of_mem_adjoin hw ?_, fun f => ?_⟩,
    fun z hz => Algebra.subset_adjoin (Or.inr (by simp [hz]))⟩
  · intro z hz
    rcases hz with hz | hz
    · exact hκ1 z hz
    · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz
      rcases hz with hz | hz
      · exact (hT z hz).2
      · exact (hs z hz).2
  constructor
  · intro hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (hTK f).1 hf
    exact ⟨g, Algebra.adjoin_mono hsub hg, h, Algebra.adjoin_mono hsub hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact K.div_mem (hAK hg) (hAK hh)
section
variable {R R' : Subalgebra k Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}
theorem MemIdealSpan.zero : MemIdealSpan R z 0 := ⟨0, fun _ => zero_mem _, by simp⟩
theorem MemIdealSpan.apply (i : ι) : MemIdealSpan R z (z i) := by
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
theorem MemIdealSpan.trans {κ : Type} [Fintype κ] {z' : κ → Ω} (h : R ≤ R') (hz : ∀ i, MemIdealSpan R' z' (z i))
    (hf : MemIdealSpan R z f) : MemIdealSpan R' z' f := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact MemIdealSpan.sum _ fun i _ => MemIdealSpan.mul_left (h (ha i)) (hz i)
theorem MemIdealSpan.valuation_lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : MemIdealSpan R z f) : w f < 1 := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul]
  calc w (a i) * w (z i) ≤ 1 * w (z i) := mul_le_mul_of_nonneg_right (hR _ (ha i)) (by positivity)
    _ < 1 := by rw [one_mul]; exact hz i
theorem memIdealSpan_iff_mem_span (hz : ∀ i, z i ∈ R) (f : R) :
    MemIdealSpan R z f ↔ f ∈ Ideal.span (Set.range fun i => (⟨z i, hz i⟩ : R)) := by
  simp only [Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext (by simp [hf])⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i => (c i).2, by rw [← hc]; simp⟩
theorem memIdealSpan_sum_elim {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} : MemIdealSpan R (Sum.elim x y) f ↔
    ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
      f = ∑ i, a i * x i + ∑ j, b j * y j := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ Sum.inl, a ∘ Sum.inr, fun i => ha _, fun j => ha _, by rw [Fintype.sum_sum_type]; rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨Sum.elim a b, by rintro (i | j); exacts [ha i, hb j], by rw [Fintype.sum_sum_type]; simp⟩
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
theorem laurentMonomial_mem {R : Subalgebra k Ω} (hu : ∀ i, u i ∈ R) {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i) : laurentMonomial u a ∈ R := by
  refine prod_mem fun i _ => ?_
  rw [← Int.toNat_of_nonneg (ha i), zpow_natCast]
  exact pow_mem (hu i) _
end

end Desingularization.LogResolution.LocalMonomialization
