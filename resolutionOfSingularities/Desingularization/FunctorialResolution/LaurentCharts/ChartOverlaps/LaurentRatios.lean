import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.LaurentRatios
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero {a : A} (ha : a ≠ 0) : algebraMap A (FractionRing A) a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_mem_ratioSet {𝔠 𝔞 IS : Ideal A} {𝔡 : Fin r → Ideal A} {d : ℕ} {h c s α : A} {δ : Fin r → A}
    (hc : c ≠ 0) (hcm : c ∈ 𝔠) (a : A) : algebraMap A (FractionRing A) a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d h c s α δ := by
  refine Or.inl (Or.inl (Or.inl (Or.inr ⟨a * c, 𝔠.mul_mem_left a hcm, ?_⟩)))
  rw [map_mul, mul_div_assoc, div_self (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hc), mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_saturated_adjoin {R₁ : Type*} [CommSemiring R₁] [Algebra R₁ (FractionRing A)] {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {γ : FractionRing A} (hΓ : (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y) {s : Set (FractionRing A)}
    (hs : ∀ z ∈ s, ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * single 0 z ∈ Y)
    (hA : ∀ a : R₁, ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * single 0 (algebraMap R₁ _ a) ∈ Y) :
    ∀ z ∈ Algebra.adjoin R₁ s, ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * single 0 z ∈ Y := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy =>
    refine hx.elim fun Mx hMx => hy.elim fun My hMy => ⟨Mx + My, ?_⟩
    have e : (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ (Mx + My) * single 0 (x + y) =
        single 0 γ ^ My * (single 0 γ ^ Mx * single 0 x) + single 0 γ ^ Mx * (single 0 γ ^ My * single 0 y) := by
      rw [single_add]; ring
    rw [e]
    exact Y.add_mem (Y.mul_mem (Y.pow_mem hΓ _) hMx) (Y.mul_mem (Y.pow_mem hΓ _) hMy)
  | mul x y _ _ hx hy =>
    refine hx.elim fun Mx hMx => hy.elim fun My hMy => ⟨Mx + My, ?_⟩
    have e : (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ (Mx + My) * single 0 (x * y) =
        (single 0 γ ^ Mx * single 0 x) * (single 0 γ ^ My * single 0 y) := by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero]; ring
    rw [e]; exact Y.mul_mem hMx hMy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.laurentRatio_mem {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] [Algebra R₁ (FractionRing A)]
    [Algebra R₂ (FractionRing A)] {O : Subalgebra R₁ (FractionRing A)} {O' : Subalgebra R₂ (FractionRing A)}
    {P : Subalgebra A (FractionRing A)} (hO : ∀ x ∈ O, x ∈ P) (hO' : ∀ x ∈ O', x ∈ P) {𝔞 𝔡 : Ideal A} {d : ℕ}
    {t t' lm lm' : FractionRing A} (ht0 : t ≠ 0) (hlm' : lm' ≠ 0)
    (ht : Submodule.span O (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span O {t})
    (ht' : Submodule.span O' (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span O' {t'})
    (hd : Submodule.span O (algebraMap A (FractionRing A) '' (𝔡 : Set A)) = Submodule.span O {t ^ d * lm})
    (hd' : Submodule.span O' (algebraMap A (FractionRing A) '' (𝔡 : Set A)) = Submodule.span O' {t' ^ d * lm'}) :
    lm * lm'⁻¹ ∈ P := by
  obtain ⟨p, hp, hpe⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ratio_mem_of_le hO' hO ht' ht
  obtain ⟨q, hq, hqe⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ratio_mem_of_le hO hO' hd hd'
  have e : lm * lm'⁻¹ = q * p ^ d := by
    rw [hpe, mul_pow] at hqe
    have ht' : t ^ d ≠ 0 := pow_ne_zero _ ht0
    have h1 : lm = q * p ^ d * lm' := mul_left_cancel₀ ht' (by rw [hqe]; ring)
    rw [h1, mul_assoc, mul_inv_cancel₀ hlm', mul_one]
  rw [e]; exact P.mul_mem hq (P.pow_mem hp _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ratioChart_saturated (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {c s α c' s' α' : A} {δ δ' : Fin r → A}
    (hc : c ≠ 0) (hs : s ≠ 0) (hα : α ≠ 0) (hδ : ∀ D, δ D ≠ 0)
    (hc' : c' ≠ 0) (hs' : s' ≠ 0) (hα' : α' ≠ 0) (hδ' : ∀ D, δ' D ≠ 0)
    (hcm : c ∈ 𝔠) (hsm : s ∈ IS) (hαm : α ∈ 𝔞 ^ d) (hδm : ∀ D, δ D ∈ 𝔡 D)
    (hcm' : c' ∈ 𝔠) (hsm' : s' ∈ IS) (hαm' : α' ∈ 𝔞 ^ d) (hδm' : ∀ D, δ' D ∈ 𝔡 D)
    {O Of' : Subalgebra k (FractionRing A)} (hrs : _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ ⊆ O)
    (hrs' : _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ' ⊆ Of')
    (hint' : ∀ x ∈ Of', IsIntegral (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ')) x)
    {φ' : FractionRing A} (hφ' : φ' ∈ Of') (hφ'0 : φ' ≠ 0) (l : Fin r → FractionRing A) :
    ∃ γ : FractionRing A, γ ≠ 0 ∧ (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧
      γ⁻¹ ∈ Algebra.adjoin k ((Of' : Set (FractionRing A)) ∪ {φ'⁻¹}) ∧
      ∀ z ∈ Algebra.adjoin k ((Of' : Set (FractionRing A)) ∪ {φ'⁻¹}),
        ∃ M : ℕ, (single 0 γ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * single 0 z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
  classical
  have hAO : ∀ a : A, algebraMap A (FractionRing A) a ∈ O := fun a => hrs (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_mem_ratioSet hc hcm a)
  have hAOf' : ∀ a : A, algebraMap A (FractionRing A) a ∈ Of' := fun a => hrs' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_mem_ratioSet hc' hcm' a)
  have hRO : ∀ x ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ), x ∈ O := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin hrs hAO
  have hR'Of' : ∀ x ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ'), x ∈ Of' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin hrs' hAOf'
  have kc := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hc; have ks := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hs; have kα := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hα
  have kc' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hc'; have ks' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hs'; have kα' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero hα'
  have kδ : ∀ D, algebraMap A (FractionRing A) (δ D) ≠ 0 := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero (hδ D)
  have kδ' : ∀ D, algebraMap A (FractionRing A) (δ' D) ≠ 0 := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.algebraMap_fractionRing_ne_zero (hδ' D)
  have mc : ∀ {y}, y ∈ 𝔠 → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    fun hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hy, rfl⟩))))
  have ms : ∀ {y}, y ∈ IS → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) s ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    fun hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨_, hy, rfl⟩)))
  have ma : ∀ (D : Fin r) {y}, y ∈ 𝔞 ^ d → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) α ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    fun D _ hy => Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, _, hy, rfl⟩))
  have md : ∀ (D : Fin r) {y}, y ∈ 𝔡 D → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) (δ D) ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    fun D _ hy => Algebra.subset_adjoin (Or.inr ⟨D, _, hy, rfl⟩)
  have mc' : ∀ {y}, y ∈ 𝔠 → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c' ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ') :=
    fun hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hy, rfl⟩))))
  have ms' : ∀ {y}, y ∈ IS → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) s' ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ') :=
    fun hy => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨_, hy, rfl⟩)))
  have ma' : ∀ (D : Fin r) {y}, y ∈ 𝔞 ^ d → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) α' ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ') :=
    fun D _ hy => Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, _, hy, rfl⟩))
  have md' : ∀ (D : Fin r) {y}, y ∈ 𝔡 D → algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) (δ' D) ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ') :=
    fun D _ hy => Algebra.subset_adjoin (Or.inr ⟨D, _, hy, rfl⟩)
  set F : Fin r → FractionRing A := fun D => algebraMap A (FractionRing A) α' / algebraMap A (FractionRing A) α *
    (algebraMap A (FractionRing A) (δ' D) / algebraMap A (FractionRing A) (δ D)) with hFdef
  set g₀ : FractionRing A := algebraMap A (FractionRing A) c' / algebraMap A (FractionRing A) c *
    (algebraMap A (FractionRing A) s' / algebraMap A (FractionRing A) s) * ∏ D, F D with hg₀def
  have hF : ∀ D, F D ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    fun D => Subalgebra.mul_mem _ (ma D hαm') (md D (hδm' D))
  have hg₀R : g₀ ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (mc hcm') (ms hsm')) (Subalgebra.prod_mem _ fun D _ => hF D)
  have hF0 : ∀ D, F D ≠ 0 := fun D => mul_ne_zero (div_ne_zero kα' kα) (div_ne_zero (kδ' D) (kδ D))
  have hg₀0 : g₀ ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero kc' kc) (div_ne_zero ks' ks))
    (Finset.prod_ne_zero_iff.mpr fun D _ => hF0 D)
  have hg₀inv : g₀⁻¹ ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ') := by
    have e : g₀⁻¹ = algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) c' *
        (algebraMap A (FractionRing A) s / algebraMap A (FractionRing A) s') *
        ∏ D, (algebraMap A (FractionRing A) α / algebraMap A (FractionRing A) α' *
          (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) (δ' D))) := by
      rw [hg₀def, mul_inv, mul_inv, ← Finset.prod_inv_distrib, inv_div, inv_div]
      congr 1
      refine Finset.prod_congr rfl fun D _ => ?_
      rw [hFdef]; simp only; rw [mul_inv, inv_div, inv_div]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (mc' hcm) (ms' hsm))
      (Subalgebra.prod_mem _ fun D _ => Subalgebra.mul_mem _ (ma' D hαm) (md' D (hδm D)))
  have hprodR : ∀ D, ∏ D' ∈ Finset.univ.erase D, F D' ∈ Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) :=
    fun D => Subalgebra.prod_mem _ fun D' _ => hF D'
  have hsat : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ', ∃ M : ℕ, g₀ ^ M * z ∈
      Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) := by
    rintro z ((((hz | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨D, y, hy, rfl⟩) | ⟨D, y, hy, rfl⟩)
    · rw [Set.mem_ofPred_eq] at hz; subst hz
      exact ⟨0, by rw [map_one, inv_one, pow_zero, one_mul]; exact Subalgebra.one_mem _⟩
    · refine ⟨1, ?_⟩
      have e : g₀ ^ 1 * (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c') =
          algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) c *
          (algebraMap A (FractionRing A) s' / algebraMap A (FractionRing A) s * ∏ D, F D) := by
        rw [pow_one, hg₀def]; generalize ∏ D, F D = P; field_simp
      rw [e]; exact Subalgebra.mul_mem _ (mc hy) (Subalgebra.mul_mem _ (ms hsm') (Subalgebra.prod_mem _ fun D _ => hF D))
    · refine ⟨1, ?_⟩
      have e : g₀ ^ 1 * (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) s') =
          algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) s *
          (algebraMap A (FractionRing A) c' / algebraMap A (FractionRing A) c * ∏ D, F D) := by
        rw [pow_one, hg₀def]; generalize ∏ D, F D = P; field_simp
      rw [e]; exact Subalgebra.mul_mem _ (ms hy) (Subalgebra.mul_mem _ (mc hcm') (Subalgebra.prod_mem _ fun D _ => hF D))
    · refine ⟨1, ?_⟩
      have e : g₀ ^ 1 * (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) α') =
          algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) α *
          (algebraMap A (FractionRing A) c' / algebraMap A (FractionRing A) c *
          (algebraMap A (FractionRing A) s' / algebraMap A (FractionRing A) s) *
          (algebraMap A (FractionRing A) (δ' D) / algebraMap A (FractionRing A) (δ D)) *
          ∏ D' ∈ Finset.univ.erase D, F D') := by
        rw [pow_one, hg₀def, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ D)]
        generalize ∏ D' ∈ Finset.univ.erase D, F D' = P
        rw [hFdef]; simp only
        have := kδ D; have := kδ' D
        field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (ma D hy) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (mc hcm') (ms hsm')) (md D (hδm' D))) (hprodR D))
    · refine ⟨1, ?_⟩
      have e : g₀ ^ 1 * (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) (δ' D)) =
          algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) (δ D) *
          (algebraMap A (FractionRing A) c' / algebraMap A (FractionRing A) c *
          (algebraMap A (FractionRing A) s' / algebraMap A (FractionRing A) s) *
          (algebraMap A (FractionRing A) α' / algebraMap A (FractionRing A) α) *
          ∏ D' ∈ Finset.univ.erase D, F D') := by
        rw [pow_one, hg₀def, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ D)]
        generalize ∏ D' ∈ Finset.univ.erase D, F D' = P
        rw [hFdef]; simp only
        have := kδ D; have := kδ' D
        field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (md D hy) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ (mc hcm') (ms hsm')) (ma D hαm')) (hprodR D))
  clear_value g₀ F
  have hR'le : Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c' s' α' δ') ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hg₀R := by
    rw [Algebra.adjoin_le_iff]; exact fun z hz => hsat z hz
  have hG₀ : (single 0 g₀ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap : IsIntegral O (algebraMap O (FractionRing A) ⟨g₀, hRO _ hg₀R⟩))
  have hOf' : ∀ z ∈ Of', ∃ M : ℕ, (single 0 g₀ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * single 0 z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
    intro z hz
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_pow_mul_isIntegral hg₀R (fun t ht => hR'le ht) (hint' z hz)
    refine ⟨M, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero]
    apply _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart
    let φ : Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ) →+* O :=
      (algebraMap (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ)) (FractionRing A)).codRestrict O
        (fun x => hRO x x.2)
    exact hM.map_of_comp_eq φ (RingHom.id (FractionRing A)) (RingHom.ext fun _ => rfl)
  obtain ⟨Mφ, hMφ⟩ := hOf' φ' hφ'
  have hMφ' : (single 0 (g₀ ^ Mφ * φ') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow]; exact hMφ
  have hΓ : (single 0 (g₀ * (g₀ ^ Mφ * φ')) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow]; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).mul_mem hG₀ hMφ
  refine ⟨g₀ * (g₀ ^ Mφ * φ'), mul_ne_zero hg₀0 (mul_ne_zero (pow_ne_zero _ hg₀0) hφ'0), hΓ, ?_, ?_⟩
  · have e : (g₀ * (g₀ ^ Mφ * φ'))⁻¹ = g₀⁻¹ ^ (Mφ + 1) * φ'⁻¹ := by
      rw [mul_inv, mul_inv, inv_pow, pow_succ]; ring
    rw [e]
    have h1 : g₀⁻¹ ∈ Algebra.adjoin k ((Of' : Set (FractionRing A)) ∪ {φ'⁻¹}) :=
      Algebra.subset_adjoin (Or.inl (hR'Of' _ hg₀inv))
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) (Algebra.subset_adjoin (Or.inr rfl))
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_saturated_adjoin hΓ ?_ ?_
    · rintro z (hz | hz)
      · obtain ⟨M, hM⟩ := hOf' z hz
        refine ⟨M, ?_⟩
        have e : (single 0 (g₀ * (g₀ ^ Mφ * φ')) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ M * single 0 z =
            (single 0 (g₀ ^ Mφ * φ')) ^ M * ((single 0 g₀) ^ M * single 0 z) := by
          rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, mul_pow]; ring
        rw [e]; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).mul_mem ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).pow_mem hMφ' _) hM
      · rw [Set.mem_singleton_iff] at hz; subst hz
        refine ⟨1, ?_⟩
        rw [pow_one, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero]
        have e : g₀ * (g₀ ^ Mφ * φ') * φ'⁻¹ = g₀ ^ (Mφ + 1) := by field_simp; ring
        rw [e, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow]; exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).pow_mem hG₀ _
    · intro a
      exact ⟨0, by rw [pow_zero, one_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l (isIntegral_algebraMap :
        IsIntegral O (algebraMap O (FractionRing A) ⟨algebraMap k (FractionRing A) a, O.algebraMap_mem a⟩))⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.LaurentRatios
