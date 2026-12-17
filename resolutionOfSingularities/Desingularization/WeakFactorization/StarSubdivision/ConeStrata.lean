import Desingularization.WeakFactorization.StarSubdivision.SncAtCharts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ}

def HasOrderVector (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (ζ : Subalgebra k K) (ρ : Fin m → ℤ) : Prop :=
  ∃ R₁ ∈ X, R₁ ≤ ζ ∧ (∀ i, ρ i ≠ 0 → R₁ ≤ ξ i) ∧
    ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₁, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, ρ i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a

def IsConeStratum (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (V : _root_.Desingularization.LogRegularModels.Model k K) (τ : Finset (Fin m → ℤ))
    (η : Subalgebra k K) : Prop :=
  η ∈ V ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X D) η ∧ (∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) η, ∃ ρ ∈ τ, HasOrderVector X D ξ ζ ρ) ∧
    ∀ ρ ∈ τ, ∃ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) η, HasOrderVector X D ξ ζ ρ

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

private theorem cs_isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a)
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

private theorem cs_frac_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ a b : A, b ∉ p ∧ f = (a : K) / (b : K) := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := hy
    refine ⟨a * d + c * b, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    have := hne b hb
    have := hne d hd
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := hy
    refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    push_cast
    rw [div_mul_div_comm]

private theorem cs_center_in_chart (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ)
    {ζ Rζ R : Subalgebra k K} (hζ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ζ) (hRζ : Rζ ∈ X)
    (hdom : _root_.Desingularization.LogRegularModels.Dominates ζ Rζ) (hR : R ∈ X) (hle : R ≤ ζ) :
    ∃ A, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ X ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ Rζ ∈ _root_.Desingularization.LogRegularModels.spec A ∧ R ≤ Rζ := by
  obtain ⟨⟨s, -, -, hsA, hXeq⟩, hsep⟩ := hS.1
  have hR' := hR
  rw [hXeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  have hspecX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXeq]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  obtain ⟨q, hq, hRq⟩ := hRA
  obtain ⟨O, hOv, hOd⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hζ
  have hOl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra O := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isLocalSubalgebra_of_isValuationSubalgebra hOv
  haveI : IsLocalRing O := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.mp hOl
  have hAR : A ≤ R := by
    rw [hRq]
    intro a ha
    exact Algebra.subset_adjoin (Or.inl ha)
  have hAO : A ≤ O := hAR.trans (hle.trans hOd.1)
  set p : Ideal A := (IsLocalRing.maximalIdeal O).comap (Subalgebra.inclusion hAO) with hp_def
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ a : A, a ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn O (a : K) := by
    intro a
    rw [hp_def, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_coe_iff (Subalgebra.inclusion hAO a)
    rw [← this]
    rfl
  have hR''O : _root_.Desingularization.LogRegularModels.localizationAt A p ≤ O := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAO hx
    · have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn O (b : K) := by
        by_contra h
        exact hb ((hmem b).mpr h)
      exact hbu.2.2
  have hdomR'' : _root_.Desingularization.LogRegularModels.Dominates O (_root_.Desingularization.LogRegularModels.localizationAt A p) := by
    refine ⟨hR''O, ?_⟩
    rintro f ⟨hf, hfu⟩
    refine ⟨hR''O hf, fun hfO => hfu ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := cs_frac_of_mem_localizationAt hp hf
    have hbO : _root_.Desingularization.LogRegularModels.IsUnitIn O (b : K) := by
      by_contra h
      exact hb ((hmem b).mpr h)
    have haO : _root_.Desingularization.LogRegularModels.IsUnitIn O (a : K) := by
      have := cs_isUnitIn_mul hfO hbO
      rwa [div_mul_cancel₀ _ hbO.2.1] at this
    have ha : a ∉ p := fun h => (hmem a).mp h haO
    refine ⟨hf, div_ne_zero haO.2.1 hbO.2.1, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2))
      (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
  have hR''X : _root_.Desingularization.LogRegularModels.localizationAt A p ∈ X := hspecX ⟨p, hp, rfl⟩
  have hOζ : _root_.Desingularization.LogRegularModels.Dominates O Rζ := ⟨hdom.1.trans hOd.1, fun x hx => hOd.2 (hdom.2 hx)⟩
  have heq : Rζ = _root_.Desingularization.LogRegularModels.localizationAt A p := hsep Rζ hRζ _ hR''X O hOv hOζ hdomR''
  have hpq : p ≤ q := by
    intro a ha
    by_contra haq
    apply (hmem a).mp ha
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      apply haq
      have : a = 0 := Subtype.ext h0
      rw [this]
      exact q.zero_mem
    refine ⟨hAO a.2, ha0, ?_⟩
    apply hOd.1
    apply hle
    rw [hRq]
    exact Algebra.subset_adjoin (Or.inr ⟨a, haq, rfl⟩)
  have hRle : R ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
    rw [hRq]
    apply Algebra.adjoin_mono
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨b, fun h => hb (hpq h), rfl⟩
  refine ⟨A, hsA A hAs, hspecX, ⟨q, hq, hRq⟩, heq ▸ ⟨p, hp, rfl⟩, heq ▸ hRle⟩

theorem le_of_le_dominates (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {ζ Rζ R : Subalgebra k K} (hζ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ζ) (hRζ : Rζ ∈ X)
    (hdom : _root_.Desingularization.LogRegularModels.Dominates ζ Rζ) (hR : R ∈ X) (hle : R ≤ ζ) : R ≤ Rζ := by
  obtain ⟨-, -, -, -, -, h⟩ := cs_center_in_chart hS hζ hRζ hdom hR hle
  exact h

open Classical in
theorem coeff_eq_of_order_formula {R₁ : Subalgebra k K} {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₁ x) {ζ : Subalgebra k K}
    {h : Fin m → ℤ} (hsupp : ∀ i, h i ≠ 0 → R₁ ≤ ξ i)
    (hf : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₁, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, h i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) (j : Fin m) :
    h j = if R₁ ≤ ξ j then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (x j : K) else 0 := by
  have key := hf (x j : K) (hx.mem_monomials j)
  by_cases hj : R₁ ≤ ξ j
  · rw [if_pos hj, key, Finset.sum_eq_single j]
    · rw [hx.order_eq j j hj, if_pos rfl, mul_one]
    · intro i _ hij
      by_cases hi : h i = 0
      · rw [hi, zero_mul]
      · rw [hx.order_eq j i (hsupp i hi), if_neg (Ne.symm hij), mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ j) h'
  · rw [if_neg hj]
    by_contra hne
    exact hj (hsupp j hne)

theorem laurent_monomial_single {x : Fin m → Kˣ} (j : Fin m) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (Pi.single j 1) = (x j : K) := by
  rw [laurent_monomial_eq_prod, Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_apply, hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem cs_isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

private theorem cs_isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (e : ℤ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ e) := by
  have hnat : ∀ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
    intro n
    induction n with
    | zero =>
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn
      exact ⟨by simpa using R.one_mem, by simp, by simpa using R.one_mem⟩
    | succ n ih => rw [pow_succ]; exact cs_isUnitIn_mul ih ha
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact hnat n
  · rw [zpow_neg, zpow_natCast]; exact cs_isUnitIn_inv (hnat n)

private theorem cs_isUnitIn_of_mul_left {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R)
    (hab : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  refine ⟨ha, left_ne_zero_of_mul hab.2.1, ?_⟩
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab.2.1
  have : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm b, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
  rw [this]
  exact R.mul_mem hb hab.2.2

private theorem cs_zpow_eq_zero {ζ : Subalgebra k K} {g : K} (hg : g ∈ ζ) (hg0 : g ≠ 0)
    (hgu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ g) {e : ℤ} (he : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (g ^ e)) : e = 0 := by
  by_contra hne
  apply hgu
  have he' : g ^ e ∈ ζ ∧ g ^ e ≠ 0 ∧ (g ^ e)⁻¹ ∈ ζ := he
  show g ∈ ζ ∧ g ≠ 0 ∧ g⁻¹ ∈ ζ
  refine ⟨hg, hg0, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -e - 1 = n := ⟨(-e - 1).toNat, by omega⟩
    have h1 : g⁻¹ = g ^ e * g ^ n := by
      rw [← zpow_natCast, ← hn, ← zpow_add₀ hg0, show e + (-e - 1) = -1 by ring, zpow_neg_one]
    rw [h1]
    exact ζ.mul_mem he'.1 (ζ.pow_mem hg n)
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, e - 1 = n := ⟨(e - 1).toNat, by omega⟩
    have h1 : g⁻¹ = (g ^ e)⁻¹ * g ^ n := by
      rw [← zpow_natCast, ← hn, ← zpow_neg, ← zpow_add₀ hg0, show -e + (e - 1) = -1 by ring,
        zpow_neg_one]
    rw [h1]
    exact ζ.mul_mem he'.2.2 (ζ.pow_mem hg n)

private theorem cs_exp_unique {ζ : Subalgebra k K} {M : Set K} {g g' a : K}
    (hgM : g ∈ M) (hg'M : g' ∈ M) (hMz : ∀ m ∈ M, m ∈ ζ ∧ m ≠ 0)
    (hgu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ g)
    (hgen : ∀ m ∈ M, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ζ (m / g ^ n))
    (hgen' : ∀ m ∈ M, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ζ (m / g' ^ n))
    {n n' : ℤ} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (a / g ^ n)) (ha' : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (a / g' ^ n')) : n = n' := by
  obtain ⟨hg, hg0⟩ := hMz g hgM
  obtain ⟨hg', hg'0⟩ := hMz g' hg'M
  obtain ⟨k₁, hk₁⟩ := hgen g' hg'M
  obtain ⟨k₂, hk₂⟩ := hgen' g hgM
  have hk₁z : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (g' / g ^ (k₁ : ℤ)) := by rwa [zpow_natCast]
  have hk₂z : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (g / g' ^ (k₂ : ℤ)) := by rwa [zpow_natCast]
  have hk : k₁ * k₂ = 1 := by
    have h : g ^ (1 - (k₁ : ℤ) * k₂) = g / g' ^ (k₂ : ℤ) * (g' / g ^ (k₁ : ℤ)) ^ (k₂ : ℤ) := by
      rw [div_zpow, ← zpow_mul, div_mul_div_comm, mul_comm (g' ^ (k₂ : ℤ)),
        mul_div_mul_right _ _ (zpow_ne_zero _ hg'0), zpow_sub₀ hg0, zpow_one]
    have := cs_zpow_eq_zero hg hg0 hgu (e := 1 - (k₁ : ℤ) * k₂) (by
      rw [h]; exact cs_isUnitIn_mul hk₂z (cs_isUnitIn_zpow hk₁z _))
    have : ((k₁ * k₂ : ℕ) : ℤ) = 1 := by push_cast; linarith
    exact_mod_cast this
  have hk₁1 : k₁ = 1 := Nat.eq_one_of_mul_eq_one_right hk
  subst hk₁1
  have ha0 : a ≠ 0 := by
    intro h0
    have := ha.2.1
    rw [h0, zero_div] at this
    exact this rfl
  have h2 : g ^ (n - n') = (a / g ^ n') / (a / g ^ n) := by
    rw [div_div_div_cancel_left' _ _ ha0, ← zpow_sub₀ hg0]
  have h3 : a / g ^ n' = a / g' ^ n' * (g' / g ^ ((1 : ℕ) : ℤ)) ^ n' := by
    rw [Nat.cast_one, zpow_one, div_zpow, div_mul_div_comm, mul_comm (g' ^ n'),
      mul_div_mul_right _ _ (zpow_ne_zero _ hg'0)]
  have := cs_zpow_eq_zero hg hg0 hgu (e := n - n') (by
    rw [h2, h3, div_eq_mul_inv]
    exact cs_isUnitIn_mul (cs_isUnitIn_mul ha' (cs_isUnitIn_zpow hk₁z n')) (cs_isUnitIn_inv ha))
  linarith

private theorem cs_ord_eq {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} {g a : K}
    (hg : g ∈ _root_.Desingularization.LogRegularModels.monomials π ζ) (hgu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ζ g)
    (hgen : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π ζ, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ζ (m / g ^ n)) {n : ℤ}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn ζ (a / g ^ n)) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ a = n := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  split_ifs with h
  · obtain ⟨g', hg', hgu', hgen', ha'⟩ := h.choose_spec
    exact (cs_exp_unique hg hg' (fun m hm => ⟨hm.1, hm.2.1⟩) hgu hgen hgen' ha ha').symm
  · exact absurd ⟨n, g, hg, hgu, hgen, ha⟩ h

private theorem cs_isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {a : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) : _root_.Desingularization.LogRegularModels.IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

private theorem cs_monomials_mono (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ)
    {A R R' : Subalgebra k K} (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A) (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X)
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec A) (hle : R ≤ R') {m : K}
    (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials D R) : m ∈ _root_.Desingularization.LogRegularModels.monomials D R' := by
  obtain ⟨S, -, -, -, hDS⟩ := hS.2 A hA hAX
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  refine ⟨hle hmR, hm0, ?_⟩
  rw [hDS R' hR']
  let I : Ideal R' := (Submodule.span R' ({m} : Set K)).comap (Algebra.linearMap R' K)
  let N : Submodule R' K := Submodule.map (Algebra.linearMap R' K) I.radical
  have hN : ∀ x : K, x ∈ N → x ∈ _root_.Desingularization.LogRegularModels.radical R' {m} := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨n, hn⟩ := hr
    refine ⟨r.2, n, ?_⟩
    have hn' : Algebra.linearMap R' K (r ^ n) ∈ Submodule.span R' ({m} : Set K) := hn
    have h' : (r : K) ^ n ∈ Submodule.span R' ({m} : Set K) := by simpa using hn'
    exact h'
  have hSN : S ⊆ N := by
    intro s hs
    have hsD : s ∈ D R := by
      rw [hDS R hR]
      exact Submodule.subset_span hs
    obtain ⟨hsR, n, hn⟩ := hmrad hsD
    have hn' : s ^ n ∈ Submodule.span R ({m} : Set K) := hn
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn'
    refine Submodule.mem_map.mpr ⟨⟨s, hle hsR⟩, ⟨n, ?_⟩, rfl⟩
    show Algebra.linearMap R' K (⟨s, hle hsR⟩ ^ n) ∈ Submodule.span R' ({m} : Set K)
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨r, hle r.2⟩, ?_⟩
    have h1 : (Algebra.linearMap R' K) (⟨s, hle hsR⟩ ^ n) = s ^ n := by simp
    rw [h1, ← hr]
    rfl
  intro x hx
  exact hN x (Submodule.span_le.mpr hSN hx)

open Classical in
theorem order_eq_coordinate (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {ζ Rζ R : Subalgebra k K} (hζ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ζ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X D) ζ)
    (hRζ : Rζ ∈ X) (hdom : _root_.Desingularization.LogRegularModels.Dominates ζ Rζ) {y : Fin m → Kˣ} (hy : DivisorCoordinates X D ξ Rζ y) (hR : R ∈ X) (hle : R ≤ ζ)
    {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R x) (j : Fin m) :
    (if R ≤ ξ j then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (x j : K) else 0) =
      if Rζ ≤ ξ j then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (y j : K) else 0 := by
  obtain ⟨A, hA, hAX, hRA, hRζA, hRle⟩ := cs_center_in_chart hS hζ hRζ hdom hR hle
  by_cases hj : R ≤ ξ j
  swap
  · rw [if_neg hj, if_neg (fun h => hj (hRle.trans h))]
  rw [if_pos hj]
  obtain ⟨-, g, hg, hgu, hgen⟩ := hc
  have hxj : (x j : K) ∈ _root_.Desingularization.LogRegularModels.monomials D Rζ :=
    cs_monomials_mono hS hA hAX hRA hRζA hRle (hx.mem_monomials j)
  have hu := hy.isUnit_div _ hxj
  by_cases hRj : Rζ ≤ ξ j
  · have hv : (fun i => if Rζ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (x j : K) else 0) = Pi.single j 1 := by
      funext i
      by_cases hi : Rζ ≤ ξ i
      · rw [if_pos hi, hx.order_eq j i (hRle.trans hi), Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg (Ne.symm hij), if_neg hij]
      · have hij : i ≠ j := fun h => hi (h ▸ hRj)
        rw [if_neg hi, Pi.single_apply, if_neg hij]
    rw [hv, laurent_monomial_single] at hu
    have huζ := cs_isUnitIn_mono hdom.1 hu
    have hyj : (y j : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) ζ :=
      mem_pullback_monomials_of_dominates hS hRζ hζ hdom (hy.mem_monomials j)
    obtain ⟨n, hn⟩ := hgen _ hyj
    have hy0 : (y j : K) ≠ 0 := (y j).ne_zero
    rw [if_pos hRj, cs_ord_eq hg hgu hgen (a := (y j : K)) (n := (n : ℤ)) (by rwa [zpow_natCast]),
      cs_ord_eq hg hgu hgen (a := (x j : K)) (n := (n : ℤ)) ?_]
    have : (x j : K) / g ^ (n : ℤ) = (x j : K) / (y j : K) * ((y j : K) / g ^ n) := by
      rw [zpow_natCast, div_mul_div_comm, mul_comm (y j : K), mul_div_mul_right _ _ hy0]
    rw [this]
    exact cs_isUnitIn_mul huζ hn
  · have hv : (fun i => if Rζ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (x j : K) else 0) = 0 := by
      funext i
      by_cases hi : Rζ ≤ ξ i
      · have hij : j ≠ i := fun h => hRj (h ▸ hi)
        rw [if_pos hi, hx.order_eq j i (hRle.trans hi), if_neg hij]
        rfl
      · rw [if_neg hi]
        rfl
    rw [hv, laurent_monomial_eq_prod] at hu
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one] at hu
    rw [if_neg hRj]
    exact cs_ord_eq hg hgu hgen (n := 0) (by rw [zpow_zero, div_one]; exact cs_isUnitIn_mono hdom.1 hu)

theorem order_vector_eq_ray (hX : ExistsDivisorCoordinates k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ : RegularFan m} {R₀ : Subalgebra k K}
    {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R') {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {ζ : Subalgebra k K} (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R')
    {g : Fin m → ℤ} (hg : g ∈ σ) (hgf : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a)
    {ρ : Fin m → ℤ} (hρ : HasOrderVector X D ξ ζ ρ) : ρ = g := by
  obtain ⟨R₁, hR₁, hR₁ζ, hsupp, hf⟩ := hρ
  obtain ⟨x₁, hx₁⟩ := exists_divisorCoordinates hX hS hR₁
  obtain ⟨hζV, hR'ζ, hc⟩ := hζ
  obtain ⟨R₂, σ₂, w₂⟩ := mem_toricModel_iff.mp hζV
  have hζloc := w₂.isLocal
  obtain ⟨y, hy⟩ := exists_divisorCoordinates hX hS w₂.mem
  have hR₀ζ : R₀ ≤ ζ := w.dominates.1.trans hR'ζ
  have hsuppg : ∀ i, g i ≠ 0 → R₀ ≤ ξ i := by
    intro i hgi
    by_contra hi
    have hmem : (fun l => (g l : ℚ)) ∈ rationalCone σ := by
      refine ⟨fun v => if v = g then 1 else 0, fun v => by show (0 : ℚ) ≤ if v = g then 1 else 0; split_ifs <;> norm_num, ?_⟩
      simp [ite_smul, Finset.sum_ite_eq', hg]
    obtain ⟨c, -, hceq⟩ := w.cone_subset hmem
    have hi' := congrFun hceq i
    rw [Finset.sum_apply] at hi'
    have hzero : ∑ v ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀,
        (c v • fun i => ((v i : ℤ) : ℚ)) i = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      unfold _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt at hv
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      have hl' : R₀ ≤ ξ l := by simpa using hl
      have hli : l ≠ i := fun h => hi (h ▸ hl')
      simp [Pi.single_apply, Ne.symm hli]
    rw [hzero] at hi'
    exact hgi (by exact_mod_cast hi')
  funext j
  rw [coeff_eq_of_order_formula hx₁ hsupp hf j, coeff_eq_of_order_formula hx hsuppg hgf j,
    order_eq_coordinate hS hζloc hc w₂.mem w₂.dominates hy hR₁ hR₁ζ hx₁ j,
    order_eq_coordinate hS hζloc hc w₂.mem w₂.dominates hy w.mem hR₀ζ hx j]

theorem mem_components_of_le {V : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R η ζ : Subalgebra k K} (hle : R ≤ η) (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π η) :
    ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V π R := by
  exact ⟨hζ.1, le_trans hle hζ.2.1, hζ.2.2⟩

theorem le_coneStratum (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
    (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ))
    {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (w : ChartWitness X D ξ Δ R₀ σ R')
    {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x) {τ : Finset (Fin m → ℤ)} {η : Subalgebra k K}
    (hη : IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) τ η) (hle : R' ≤ η) :
    τ ⊆ σ ∧ ∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R', ∀ g ∈ σ,
      (∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ a = ∑ i, g i * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a) → (η ≤ ζ ↔ g ∈ τ) := by
  obtain ⟨-, -, hη₁, hη₂⟩ := hη
  refine ⟨?_, ?_⟩
  · intro ρ hρ
    obtain ⟨ζ, hζ, hζρ⟩ := hη₂ ρ hρ
    have hζ' := mem_components_of_le hle hζ
    obtain ⟨g, hg, hgf, -⟩ := exists_ray hD hS hF hr hp hV w hx hζ'
    rw [order_vector_eq_ray hX hS w hx hζ' hg hgf hζρ]
    exact hg
  · intro ζ hζ g hg hgf
    constructor
    · intro hηζ
      have hζη : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components
          (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ)
          (_root_.Desingularization.LogRegularModels.pullback X D) η := ⟨hζ.1, hηζ, hζ.2.2⟩
      obtain ⟨ρ, hρ, hζρ⟩ := hη₁ ζ hζη
      rw [← order_vector_eq_ray hX hS w hx hζ hg hgf hζρ]
      exact hρ
    · intro hgτ
      obtain ⟨ζ', hζ', hζ'g⟩ := hη₂ g hgτ
      have hζ'' := mem_components_of_le hle hζ'
      obtain ⟨g', hg', hg'f, -⟩ := exists_ray hD hS hF hr hp hV w hx hζ''
      have hgg' : g = g' := order_vector_eq_ray hX hS w hx hζ'' hg' hg'f hζ'g
      subst hgg'
      have hζζ' : ζ = ζ' := ray_injective hD hS hF hr hp w hζ hζ'' hg hgf hg'f
      rw [hζζ']
      exact hζ'.2.1

end
end Desingularization.WeakFactorization.StarSubdivision
