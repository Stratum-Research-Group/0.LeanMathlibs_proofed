import Desingularization.WeakFactorization.StarSubdivision.RayComponentDictionary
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
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hb : b ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    a * b ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  obtain ⟨haR, ha0, haD⟩ := ha
  obtain ⟨hbR, hb0, hbD⟩ := hb
  refine ⟨mul_mem haR hbR, mul_ne_zero ha0 hb0, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := haD hf
  obtain ⟨-, p, hp⟩ := hbD hf
  refine ⟨hfR, n + p, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn at hn hp ⊢
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn hp ⊢
  obtain ⟨r, hr⟩ := hn
  obtain ⟨s, hs⟩ := hp
  refine ⟨r * s, ?_⟩
  rw [pow_add, ← hr, ← hs]
  change ((r * s : R) : K) * (a * b) = ((r : K) * a) * ((s : K) * b)
  push_cast
  ring

private lemma isUnitIn_inv {R : Subalgebra k K} {u : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R u) : _root_.Desingularization.LogRegularModels.IsUnitIn R u⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h3, inv_ne_zero h2, by rw [inv_inv]; exact h1⟩

private lemma isUnitIn_mul {R : Subalgebra k K} {u w : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (hw : _root_.Desingularization.LogRegularModels.IsUnitIn R w) : _root_.Desingularization.LogRegularModels.IsUnitIn R (u * w) := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨h4, h5, h6⟩ := hw
  exact ⟨mul_mem h1 h4, mul_ne_zero h2 h5, by rw [mul_inv]; exact mul_mem h3 h6⟩

private lemma isUnitIn_div {R : Subalgebra k K} {u w : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (hw : _root_.Desingularization.LogRegularModels.IsUnitIn R w) : _root_.Desingularization.LogRegularModels.IsUnitIn R (u / w) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hu (isUnitIn_inv hw)

private lemma isUnitIn_pow {R : Subalgebra k K} {u : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (u ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih h

private lemma isUnitIn_zpow {R : Subalgebra k K} {u : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (n : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (u ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow h n
  | negSucc n =>
    rw [zpow_negSucc]
    exact isUnitIn_inv (isUnitIn_pow h (n + 1))

theorem prod_isUnit {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  refine Finset.prod_induction f (fun y => _root_.Desingularization.LogRegularModels.IsUnitIn R y) (fun a b ha hb => ?_) ?_ h
  · obtain ⟨h1, h2, h3⟩ := ha
    obtain ⟨h4, h5, h6⟩ := hb
    exact ⟨mul_mem h1 h4, mul_ne_zero h2 h5, by rw [mul_inv]; exact mul_mem h3 h6⟩
  · exact ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩

theorem laurent_monomial_eq_prod {m : ℕ} (x : Fin m → Kˣ) (χ : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ = ∏ i, (x i : K) ^ χ i := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem adjoin_union_le_iff {R₀ S : Subalgebra k K} {T : Set K} :
    Algebra.adjoin k ((R₀ : Set K) ∪ T) ≤ S ↔ R₀ ≤ S ∧ T ⊆ S := by
  rw [Algebra.adjoin_le_iff, Set.union_subset_iff, SetLike.coe_subset_coe]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem divisor_ideal_subset (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : D R ⊆ R := by
  obtain ⟨hN, hC, -, -, -, -⟩ := hS
  obtain ⟨⟨s, -, -, hsA, hXs⟩, -⟩ := hN
  have hR' := hR
  rw [hXs] at hR'
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR'
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hAs
  obtain ⟨S, -, hSA, -, hD⟩ := hC A (hsA A hAs) hAX
  have hAR : A ≤ R := by
    obtain ⟨p, -, hp⟩ := hRA
    rw [hp]
    intro y hy
    exact Algebra.subset_adjoin (Set.mem_union_left _ hy)
  intro f hf
  rw [hD R hRA] at hf
  unfold _root_.Desingularization.LogRegularModels.spanIn at hf
  refine Submodule.span_induction (p := fun y _ => y ∈ R) ?_ ?_ ?_ ?_ hf
  · intro y hy
    exact hAR (hSA hy)
  · exact zero_mem R
  · intro y z _ _ hy hz
    exact add_mem hy hz
  · intro r y _ hy
    change (r : K) * y ∈ R
    exact mul_mem r.2 hy

theorem one_mem_monomials (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials D R := by
  refine ⟨one_mem R, one_ne_zero, fun f hf => ⟨divisor_ideal_subset hS hR hf, 0, ?_⟩⟩
  rw [pow_zero]
  exact Submodule.subset_span (Set.mem_singleton 1)

theorem pow_mem_monomials (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.monomials D R)
    (n : ℕ) : a ^ n ∈ _root_.Desingularization.LogRegularModels.monomials D R := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact one_mem_monomials hS hR
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_monomials ih ha

open Classical in
structure DivisorCoordinates (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (R₀ : Subalgebra k K) (x : Fin m → Kˣ) :
    Prop where
  one : ∀ i, ¬ R₀ ≤ ξ i → (x i : K) = 1
  mem_monomials : ∀ i, (x i : K) ∈ _root_.Desingularization.LogRegularModels.monomials D R₀
  order_eq : ∀ i j, R₀ ≤ ξ j → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ j) (x i : K) = if i = j then 1 else 0
  isUnit_div : ∀ a ∈ _root_.Desingularization.LogRegularModels.monomials D R₀, _root_.Desingularization.LogRegularModels.IsUnitIn R₀ (a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0))

theorem exists_divisorCoordinates (hX : ExistsDivisorCoordinates k) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) :
    ∃ x : Fin m → Kˣ, DivisorCoordinates X D ξ R₀ x := by
  obtain ⟨x, h1, h2, h3, h4⟩ := hX K X D m ξ hS R₀ hR₀
  exact ⟨x, h1, h2, h3, h4⟩

theorem laurent_monomial_mem_monomials (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {p : Fin m → ℤ} (hp : ∀ i, 0 ≤ p i) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x p ∈ _root_.Desingularization.LogRegularModels.monomials D R₀ := by
  simp only [laurent_monomial_eq_prod]
  refine Finset.prod_induction _ (fun y => y ∈ _root_.Desingularization.LogRegularModels.monomials D R₀) (fun a b ha hb => mul_mem_monomials ha hb) (one_mem_monomials hS hR₀) ?_
  intro i _
  have e : (x i : K) ^ p i = (x i : K) ^ (p i).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (hp i)]
  rw [e]
  exact pow_mem_monomials hS hR₀ (hx.mem_monomials i) _

theorem order_laurent_monomial (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {j : Fin m} (hj : R₀ ≤ ξ j) (χ : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ j) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ) = χ j := by
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  obtain ⟨hN, hC, -, -, ⟨-, hcomp, -⟩, -⟩ := hS
  obtain ⟨hξX, hbc⟩ := hcomp j
  obtain ⟨-, g, hg, hgU, hgall⟩ := hbc
  have gen : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.IsMonomialGenerator D (ξ j) g := ⟨hg, hgU, hgall⟩
  have hg0 : g ≠ 0 := hg.2.1
  have hunit : ∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn (ξ j) ((x i : K) / g ^ (if i = j then (1 : ℤ) else 0)) := by
    intro i
    have hmem := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_monomials_of_le hI hN hC hR₀ hξX hj (hx.mem_monomials i)
    obtain ⟨n, hn, hord⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.exists_ord_eq_natCast_of_mem_monomials gen hmem
    rw [hx.order_eq i j hj] at hord
    rw [hord, zpow_natCast]
    exact hn
  have key : ∀ i, (g ^ (if i = j then (1 : ℤ) else 0)) ^ χ i = if i = j then g ^ χ j else 1 := by
    intro i
    split_ifs with h
    · subst h
      simp
    · simp
  have e : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ / g ^ χ j = ∏ i, ((x i : K) / g ^ (if i = j then (1 : ℤ) else 0)) ^ χ i := by
    rw [laurent_monomial_eq_prod]
    simp only [div_zpow, Finset.prod_div_distrib, key, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  apply Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.ord_eq_of_isUnit_div_zpow gen
  rw [e]
  exact prod_isUnit _ _ (fun i _ => isUnitIn_zpow (hunit i) (χ i))

theorem max_sub_max_neg (a : ℤ) : max a 0 - max (-a) 0 = a := by
  omega

private lemma coord_eq_zero_of_not_le {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)} (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀))
    {v : Fin m → ℤ} (hv : v ∈ σ) {i : Fin m} (hi : ¬ R₀ ≤ ξ i) : v i = 0 := by
  classical
  have hvq : (fun l => (v l : ℚ)) ∈ rationalCone σ := by
    refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [ite_smul, Finset.sum_ite_eq', hv]
  obtain ⟨c, -, heq⟩ := hσ hvq
  have h := congrFun heq i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_zero] at h
  · exact_mod_cast h
  · intro w hw
    unfold _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt at hw
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
    have hli : l ≠ i := fun h => hi (h ▸ (Finset.mem_filter.mp hl).2)
    rw [Pi.single_eq_of_ne hli.symm]
    simp

theorem laurent_monomial_mem_dual_monomials (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {σ : Finset (Fin m → ℤ)} (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀)) (χ : Fin m → ℤ)
    (hχ : ∀ v ∈ σ, 0 ≤ pairing χ v) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ σ := by
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => max (χ i) 0), laurent_monomial_mem_monomials hS hR₀ hx (fun i => le_max_right _ _),
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => max (-χ i) 0), laurent_monomial_mem_monomials hS hR₀ hx (fun i => le_max_right _ _), ?_, ?_⟩
  · simp only [laurent_monomial_eq_prod]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_sub₀ (Units.ne_zero (x i)), max_sub_max_neg]
  · intro v hv
    have hterm : ∀ i, v i * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => max (χ i) 0)) - Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => max (-χ i) 0))) = χ i * v i := by
      intro i
      by_cases hi : R₀ ≤ ξ i
      · simp only [order_laurent_monomial hS hR₀ hx hi]
        rw [max_sub_max_neg]
        ring
      · rw [coord_eq_zero_of_not_le hσ hv hi]
        ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact hχ v hv

private lemma laurent_ne_zero {m : ℕ} (x : Fin m → Kˣ) (χ : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ≠ 0 := by
  rw [laurent_monomial_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (Units.ne_zero (x i)))

private lemma laurent_sub {m : ℕ} (x : Fin m → Kˣ) (α β : Fin m → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (α - β) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x α / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x β := by
  simp only [laurent_monomial_eq_prod, Pi.sub_apply]
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun i _ => zpow_sub₀ (Units.ne_zero (x i)) _ _)

theorem exists_unit_mul_of_mem_dual_monomials {R₀ : Subalgebra k K} {x : Fin m → Kˣ} (hx : DivisorCoordinates X D ξ R₀ x)
    {σ : Finset (Fin m → ℤ)} (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀)) {f : K} (hf : f ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ σ) :
    ∃ c, _root_.Desingularization.LogRegularModels.IsUnitIn R₀ c ∧ ∃ χ : Fin m → ℤ, f = c * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∧ ∀ v ∈ σ, 0 ≤ pairing χ v := by
  classical
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := hf
  have hua := hx.isUnit_div a ha
  have hub := hx.isUnit_div b hb
  refine ⟨(a / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0)) / (b / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b else 0)),
    isUnitIn_div hua hub, (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0) - (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b else 0), ?_, ?_⟩
  · have hb0 : b ≠ 0 := hb.2.1
    have h1 := laurent_ne_zero x (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0)
    have h2 := laurent_ne_zero x (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b else 0)
    rw [laurent_sub]
    field_simp
  · intro v hv
    have hterm : ∀ i, ((fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a else 0) - (fun i => if R₀ ≤ ξ i then Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b else 0)) i * v i = v i * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a - Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b) := by
      intro i
      by_cases hi : R₀ ≤ ξ i
      · simp only [Pi.sub_apply, hi, if_true]
        ring
      · rw [coord_eq_zero_of_not_le hσ hv hi]
        ring
    unfold pairing
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact hab v hv

theorem adjoin_dual_monomials_le_iff (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {σ : Finset (Fin m → ℤ)} (hσ : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀)) (S : Subalgebra k K) :
    Algebra.adjoin k ((R₀ : Set K) ∪ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ σ) ≤ S ↔
      R₀ ≤ S ∧ ∀ χ : Fin m → ℤ, (∀ v ∈ σ, 0 ≤ pairing χ v) → Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ S := by
  rw [adjoin_union_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun χ hχ => h2 (laurent_monomial_mem_dual_monomials hS hR₀ hx hσ χ hχ)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    obtain ⟨c, hc, χ, rfl, hχ⟩ := exists_unit_mul_of_mem_dual_monomials hx hσ hf
    exact mul_mem (h1 hc.1) (h2 χ hχ)

end
end Desingularization.WeakFactorization.StarSubdivision
