import Foliation.Curves.GlobalStep.PreGoodStatements
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section Arith
variable {K : Type*} [Field K]

theorem exists_int_val_eq_of_ne_zero (ν : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) : ∃ a : ℤ, ν x = a := by
  have h1 : ν x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
  exact ⟨a, ha.symm⟩

theorem nsmul_intCast_eq_mul (m : ℕ) (a : ℤ) : m • (a : WithTop ℤ) = ((m * a : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_nsmul, nsmul_eq_mul]

theorem nsmul_intCast_add_intCast (m : ℕ) (c a : ℤ) :
    m • (c : WithTop ℤ) + (a : WithTop ℤ) = ((m * c + a : ℤ) : WithTop ℤ) := by
  rw [nsmul_intCast_eq_mul]; norm_cast

theorem nsmul_top_of_pos {m : ℕ} (hm : 0 < m) : m • (⊤ : WithTop ℤ) = ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [succ_nsmul]; exact WithTop.add_top _

theorem orderOfDerivationLE_exists_int_witness {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} (hm : 0 < m) {a : ℤ}
    (h : OrderOfDerivationLE μ θ m (a : WithTop ℤ)) :
    ∃ f : K, f ≠ 0 ∧ ∃ c d : ℤ, μ f = c ∧ μ (θ f) = d ∧ (m : ℤ) * d ≤ m * c + a := by
  obtain ⟨f, hf, hle⟩ := h
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero μ hf
  by_cases hθ : θ f = 0
  · exfalso
    rw [hθ, AddValuation.map_zero, nsmul_top_of_pos hm, hc, nsmul_intCast_add_intCast] at hle
    exact WithTop.not_top_le_coe _ hle
  · obtain ⟨d, hd⟩ := exists_int_val_eq_of_ne_zero μ hθ
    rw [hd, hc, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    exact ⟨f, hf, c, d, hc, hd, hle⟩

theorem orderOfDerivationLE_of_int_witness {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} {a : ℤ} {f : K} (hf : f ≠ 0)
    {c d : ℤ} (hc : μ f = c) (hd : μ (θ f) = d) (h : (m : ℤ) * d ≤ m * c + a) :
    OrderOfDerivationLE μ θ m (a : WithTop ℤ) := by
  refine ⟨f, hf, ?_⟩
  rw [hc, hd, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
  exact h

theorem orderOfDerivationEq_int_le {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} {a : ℤ}
    (h : OrderOfDerivationEq μ θ m (a : WithTop ℤ)) {f : K} (hf : f ≠ 0) {c d : ℤ} (hc : μ f = c)
    (hd : μ (θ f) = d) : (m : ℤ) * c + a ≤ m * d := by
  have := h.1 f hf
  rwa [hc, hd, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at this

theorem orderOfDerivationEq_exists_int_witness {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} (hm : 0 < m) {a : ℤ}
    (h : OrderOfDerivationEq μ θ m (a : WithTop ℤ)) :
    ∃ f : K, f ≠ 0 ∧ ∃ c d : ℤ, μ f = c ∧ μ (θ f) = d ∧ (m : ℤ) * d = m * c + a := by
  obtain ⟨f, hf, heq⟩ := h.2
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero μ hf
  by_cases hθ : θ f = 0
  · exfalso
    rw [hθ, AddValuation.map_zero, nsmul_top_of_pos hm, hc, nsmul_intCast_add_intCast] at heq
    exact WithTop.top_ne_coe heq
  · obtain ⟨d, hd⟩ := exists_int_val_eq_of_ne_zero μ hθ
    rw [hd, hc, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_inj] at heq
    exact ⟨f, hf, c, d, hc, hd, heq⟩

theorem orderOfDerivationEq_of_int_witness {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m : ℕ} {a : ℤ}
    (hall : ∀ f : K, f ≠ 0 → ∀ c d : ℤ, μ f = c → μ (θ f) = d → (m : ℤ) * c + a ≤ m * d)
    {f : K} (hf : f ≠ 0) {c d : ℤ} (hc : μ f = c) (hd : μ (θ f) = d) (heq : (m : ℤ) * d = m * c + a) :
    OrderOfDerivationEq μ θ m (a : WithTop ℤ) := by
  refine ⟨fun f' hf' => ?_, f, hf, ?_⟩
  · obtain ⟨c', hc'⟩ := exists_int_val_eq_of_ne_zero μ hf'
    by_cases hθ : θ f' = 0
    · rw [hθ, AddValuation.map_zero]
      by_cases hm : m = 0
      · subst hm; simp at heq ⊢; omega
      · rw [nsmul_top_of_pos (Nat.pos_of_ne_zero hm)]; exact le_top
    · obtain ⟨d', hd'⟩ := exists_int_val_eq_of_ne_zero μ hθ
      rw [hc', hd', nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact hall f' hf' c' d' hc' hd'
  · rw [hc, hd, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, heq]

theorem orderOfDerivationEq_index_mul_unique {μ : AddValuation K (WithTop ℤ)} {θ : K → K} {m' n : ℕ} (hm : 0 < m') (hn : 0 < n)
    {a b : ℤ} (ha : OrderOfDerivationEq μ θ (n * m') (a : WithTop ℤ)) (hb : OrderOfDerivationEq μ θ m' (b : WithTop ℤ)) :
    a = n * b := by
  obtain ⟨f1, hf1, c1, d1, hc1, hd1, he1⟩ := orderOfDerivationEq_exists_int_witness (Nat.mul_pos hn hm) ha
  obtain ⟨f2, hf2, c2, d2, hc2, hd2, he2⟩ := orderOfDerivationEq_exists_int_witness hm hb
  have i1 := orderOfDerivationEq_int_le ha hf2 hc2 hd2
  have i2 := orderOfDerivationEq_int_le hb hf1 hc1 hd1
  push_cast at he1 i1
  have hm' : (0 : ℤ) < m' := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn

  have h1 : a = n * m' * (d1 - c1) := by linarith
  have h2 : b = m' * (d2 - c2) := by linarith
  have h3 : (n : ℤ) * m' * (d1 - c1) ≤ n * m' * (d2 - c2) := by linarith
  have h4 : (m' : ℤ) * (d2 - c2) ≤ m' * (d1 - c1) := by linarith
  have h5 : d1 - c1 ≤ d2 - c2 := le_of_mul_le_mul_left h3 (mul_pos hn' hm')
  have h6 : d2 - c2 ≤ d1 - c1 := le_of_mul_le_mul_left h4 hm'
  have h7 : d1 - c1 = d2 - c2 := le_antisymm h5 h6
  rw [h1, h2, h7]; ring

end Arith

section Geo
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem mem_open_of_generisation {W V : Model k K} (hW : IsNormalVariety W) (hV : IsOpenSubspace V W) {R E : Subalgebra k K}
    (hR : R ∈ V) (hE : E ∈ W) (hRE : R ≤ E) : E ∈ V := by
  obtain ⟨A, -, hRA, hAV⟩ := hV.2 R hR
  have h1 : E ∈ spec R := ((ChartProperties.normalVarietyProperties k).gen hW (hV.1 hR)).2 ⟨hE, hRE⟩
  exact hAV ((ChartProperties.subalgebraSpectrumProperties k).trans hRA h1)

theorem isVariety_of_isPrincipalizingBlowupModel {D : Derivation k K K} {X W : Model k K} (hX : IsNormalVariety X)
    (hW : IsPrincipalizingBlowupModel D X W) : IsNormalVariety W := by
  obtain ⟨J, hJ, -, rfl, -⟩ := hW
  exact ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ).1

theorem isPrimeDivisorPoint_iff_of_common_open {W W' V : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W')
    (hV : IsOpenSubspace V W) (hV' : IsOpenSubspace V W') {R E : Subalgebra k K} (hR : R ∈ V) (hRE : R ≤ E) :
    IsPrimeDivisorPoint W E ↔ IsPrimeDivisorPoint W' E := by
  constructor
  · rintro ⟨hE, hd⟩; exact ⟨hV'.1 (mem_open_of_generisation hW hV hR hE hRE), hd⟩
  · rintro ⟨hE, hd⟩; exact ⟨hV.1 (mem_open_of_generisation hW' hV' hR hE hRE), hd⟩

theorem isDeltaLocalEquation_iff_of_common_open {D : Derivation k K K} {X W W' V : Model k K} (hW : IsNormalVariety W)
    (hW' : IsNormalVariety W') (hV : IsOpenSubspace V W) (hV' : IsOpenSubspace V W') {m : ℕ} {R : Subalgebra k K}
    (hR : R ∈ V) (g : K) : IsDeltaLocalEquation D X W m R g ↔ IsDeltaLocalEquation D X W' m R g := by
  unfold IsDeltaLocalEquation
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun E hE hRE => h E ((isPrimeDivisorPoint_iff_of_common_open hW hW' hV hV' hR hRE).2 hE) hRE⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun E hE hRE => h E ((isPrimeDivisorPoint_iff_of_common_open hW hW' hV hV' hR hRE).1 hE) hRE⟩

theorem mem_preimageNonGoodLocus_iff_of_common_subset {D : Derivation k K K} {X W W' V : Model k K} (hVW : V ⊆ W) (hVW' : V ⊆ W')
    {R : Subalgebra k K} (hR : R ∈ V) : R ∈ preimageNonGoodLocus D X W ↔ R ∈ preimageNonGoodLocus D X W' := by
  unfold preimageNonGoodLocus
  exact ⟨fun h => ⟨hVW' hR, h.2⟩, fun h => ⟨hVW hR, h.2⟩⟩

theorem isPreGood_of_common_open {D : Derivation k K K} {X W W' V : Model k K} (hW : IsNormalVariety W)
    (hW' : IsNormalVariety W') (hV : IsOpenSubspace V W) (hV' : IsOpenSubspace V W') (h : IsPreGood D X W V) :
    IsPreGood D X W' V := by
  obtain ⟨-, m, hm, hE, hL⟩ := h
  refine ⟨hV', m, hm, fun R hR => ?_, fun μ hμ R hR hc hZ OX hOX hd l hl g hg => ?_⟩
  · obtain ⟨g, hg⟩ := hE R hR
    exact ⟨g, (isDeltaLocalEquation_iff_of_common_open hW hW' hV hV' hR g).1 hg⟩
  · exact hL μ hμ R hR hc ((mem_preimageNonGoodLocus_iff_of_common_subset hV.1 hV'.1 hR).2 hZ) OX hOX hd l hl g
      ((isDeltaLocalEquation_iff_of_common_open hW hW' hV hV' hR g).2 hg)

end Geo

theorem preGoodIndependentOfModel : PreGoodIndependentOfModel.{u} := by
  intro k K _ _ _ _ D X W W' V hX hW hW' hV hV'
  have := perfectBaseField_of_charZero' k
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX hW
  have hWv' := isVariety_of_isPrincipalizingBlowupModel hX hW'
  exact ⟨isPreGood_of_common_open hWv hWv' hV hV', isPreGood_of_common_open hWv' hWv hV' hV⟩

end Foliation.Curves.GlobalStep
