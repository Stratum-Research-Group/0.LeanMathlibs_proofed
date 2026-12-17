import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.IntersectionCentre
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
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
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma pb_iu_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

private lemma pb_iu_inv {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) : _root_.Desingularization.LogRegularModels.IsUnitIn R a⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

private lemma pb_iu_one (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private lemma pb_iu_ne {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) : a ≠ 0 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at ha
  exact ha.2.1

private lemma pb_iu_mono {R S : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (h : R ≤ S) : _root_.Desingularization.LogRegularModels.IsUnitIn S a := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  exact ⟨h ha.1, ha.2.1, h ha.2.2⟩

private lemma pb_iu_pow {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact pb_iu_one R
  | succ n ih => rw [pow_succ]; exact pb_iu_mul ih ha

private lemma pb_iu_zpow {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (z : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a ^ z) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact pb_iu_pow ha n
  · rw [zpow_neg, zpow_natCast]; exact pb_iu_inv (pb_iu_pow ha n)

private lemma pb_mem_span1 {R : Subalgebra k K} {x g : K} : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ a ∈ R, x = a * g := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

private lemma pb_mem_rad {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.radical R S ↔ x ∈ R ∧ ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.radical
  rfl

private lemma pb_mono {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m : K} :
    m ∈ _root_.Desingularization.LogRegularModels.monomials π R ↔ m ∈ R ∧ m ≠ 0 ∧ π R ⊆ _root_.Desingularization.LogRegularModels.radical R {m} := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rfl

theorem exists_dominated_of_mem_normalizedBlowup {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at h
  obtain ⟨R, hR, _j, _hj, _hj0, _A, _hA, _hR', hD⟩ := h
  exact ⟨R, hR, hD⟩

theorem mul_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  rw [pb_mono] at hm hm' ⊢
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun x hx => ?_⟩
  obtain ⟨hxR, n, hn⟩ := pb_mem_rad.1 (hm.2.2 hx)
  obtain ⟨_, n', hn'⟩ := pb_mem_rad.1 (hm'.2.2 hx)
  obtain ⟨a, ha, ha'⟩ := pb_mem_span1.1 hn
  obtain ⟨b, hb, hb'⟩ := pb_mem_span1.1 hn'
  exact pb_mem_rad.2 ⟨hxR, n + n', pb_mem_span1.2 ⟨a * b, R.mul_mem ha hb, by rw [pow_add, ha', hb']; ring⟩⟩

theorem unit_mul_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {u m : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    u * m ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  rw [pb_mono] at hm ⊢
  have hu' := hu
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu'
  refine ⟨R.mul_mem hu'.1 hm.1, mul_ne_zero hu'.2.1 hm.2.1, fun x hx => ?_⟩
  obtain ⟨hxR, n, hn⟩ := pb_mem_rad.1 (hm.2.2 hx)
  obtain ⟨a, ha, ha'⟩ := pb_mem_span1.1 hn
  refine pb_mem_rad.2 ⟨hxR, n, pb_mem_span1.2 ⟨a * u⁻¹, R.mul_mem ha hu'.2.2, ?_⟩⟩
  rw [ha']
  field_simp [hu'.2.1]

theorem one_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  rw [pb_mono]
  exact ⟨R.one_mem, one_ne_zero, fun x hx => pb_mem_rad.2 ⟨hπ hx, 1, pb_mem_span1.2 ⟨x, hπ hx, by ring⟩⟩⟩

theorem pow_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) :
    ∀ n : ℕ, m ^ n ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact one_mem_monomials hπ
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hm

theorem prod_pow_mem_monomials {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (α : ι → ℕ) (hf : ∀ c ∈ s, f c ∈ _root_.Desingularization.LogRegularModels.monomials π R) : (∏ c ∈ s, f c ^ α c) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_mem_monomials hπ
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_monomials (pow_mem_monomials hπ (hf a (Finset.mem_insert_self a s)) (α a))
      (ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)))

private lemma pb_zpow_eq_zero {R : Subalgebra k K} {g : K} (hgR : g ∈ R) (hg0 : g ≠ 0)
    (hgu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R g) {z : ℤ} (hz : _root_.Desingularization.LogRegularModels.IsUnitIn R (g ^ z)) : z = 0 := by
  have key : ∀ n : ℕ, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (g ^ (n + 1)) := by
    intro n hn
    apply hgu
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hn ⊢
    refine ⟨hgR, hg0, ?_⟩
    have h : g⁻¹ = g ^ n * (g ^ (n + 1))⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hg0), one_mul]
    rw [h]
    exact R.mul_mem (R.pow_mem hgR n) hn.2.2
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rcases n with _ | n
    · simp
    · rw [zpow_natCast] at hz
      exact absurd hz (key n)
  · rcases n with _ | n
    · simp
    · rw [zpow_neg, zpow_natCast] at hz
      have h2 := pb_iu_inv hz
      rw [inv_inv] at h2
      exact absurd h2 (key n)

private lemma pb_gen_unique {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g₁ g₂ x : K}
    (h₁m : g₁ ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) (h₁u : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ g₁)
    (h₁g : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (m / g₁ ^ n))
    (h₂m : g₂ ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) (h₂g : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (m / g₂ ^ n))
    {n₁ n₂ : ℤ} (hx₁ : _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x / g₁ ^ n₁)) (hx₂ : _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x / g₂ ^ n₂)) : n₁ = n₂ := by
  have hg₁R : g₁ ∈ ξ := (pb_mono.1 h₁m).1
  have hg₁0 : g₁ ≠ 0 := (pb_mono.1 h₁m).2.1
  have hg₂0 : g₂ ≠ 0 := (pb_mono.1 h₂m).2.1
  obtain ⟨a, ha⟩ := h₁g g₂ h₂m
  obtain ⟨b, hb⟩ := h₂g g₁ h₁m
  have hab : a * b = 1 := by
    have e : g₁ ^ ((1 : ℤ) - ((a * b : ℕ) : ℤ)) = (g₁ / g₂ ^ b) * (g₂ / g₁ ^ a) ^ b := by
      rw [zpow_sub₀ hg₁0, zpow_one, zpow_natCast, div_pow, ← pow_mul]
      field_simp
    have h0 := pb_zpow_eq_zero hg₁R hg₁0 h₁u (by rw [e]; exact pb_iu_mul hb (pb_iu_pow ha b))
    omega
  have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
  subst ha1
  rw [pow_one] at ha
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_div] at hx₁
    exact pb_iu_ne hx₁ rfl
  have e : g₁ ^ (n₂ - n₁) = (x / g₁ ^ n₁) * (x / g₂ ^ n₂)⁻¹ * ((g₂ / g₁) ^ n₂)⁻¹ := by
    rw [zpow_sub₀ hg₁0, div_zpow]
    field_simp
  have h0 := pb_zpow_eq_zero hg₁R hg₁0 h₁u (by
    rw [e]; exact pb_iu_mul (pb_iu_mul hx₁ (pb_iu_inv hx₂)) (pb_iu_inv (pb_iu_zpow ha n₂)))
  omega

private lemma pb_ord_eq {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {g x : K} {n : ℤ}
    (hgm : g ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) (hgu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ g)
    (hgg : ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n))
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n)) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ x = n := by
  have h : ∃ n : ℤ, ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ g ∧
      (∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n)) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x / g ^ n) :=
    ⟨n, g, hgm, hgu, hgg, hx⟩
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
  split
  · next h' =>
    obtain ⟨g', hg'm, hg'u, hg'g, hx'⟩ := h'.choose_spec
    exact pb_gen_unique hg'm hg'u hg'g hgm hgg hx' hx
  · next h' => exact absurd h h'

private lemma pb_bc {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) :
    ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ g ∧ ∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ, ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (m / g ^ n) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent at hc
  exact hc.2

theorem ord_one {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ 1 = 0 := by
  obtain ⟨g, hgm, hgu, hgg⟩ := pb_bc hc
  have h1 : _root_.Desingularization.LogRegularModels.IsUnitIn ξ ((1 : K) / g ^ (0 : ℤ)) := by
    rw [zpow_zero, div_one]; exact pb_iu_one ξ
  exact pb_ord_eq hgm hgu hgg h1

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

theorem ord_mul {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) {m m' : K}
    (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) (hm' : m' ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (m * m') = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m + Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m' := by
  exact ((F.local_toric_structure.ordF K π ξ hp hc).1 m hm m' hm').1

theorem ord_unit_mul {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ) {u : K}
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn ξ u) (x : K) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (u * x) = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ x := by
  exact (F.local_toric_structure.ordF K π ξ hp hc).2 u hu x

theorem ord_pow {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ)
    (hπ : π ξ ⊆ ξ) {m : K} (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) :
    ∀ n : ℕ, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (m ^ n) = n * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ m := by
  intro n
  induction n with
  | zero => rw [pow_zero, ord_one hc]; simp
  | succ n ih =>
    rw [pow_succ, ord_mul F hp hc (pow_mem_monomials hπ hm n) hm, ih]
    push_cast
    ring

theorem ord_prod_pow {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ) (hc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π ξ)
    (hπ : π ξ ⊆ ξ) {ι : Type*} (s : Finset ι) (f : ι → K) (α : ι → ℕ) (hf : ∀ c ∈ s, f c ∈ _root_.Desingularization.LogRegularModels.monomials π ξ) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (∏ c ∈ s, f c ^ α c) = ∑ c ∈ s, (α c : ℤ) * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact ord_one hc
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ord_mul F hp hc (pow_mem_monomials hπ (hf a (Finset.mem_insert_self a s)) (α a))
        (prod_pow_mem_monomials hπ s f α (fun c hc' => hf c (Finset.mem_insert_of_mem hc'))),
      ord_pow F hp hc hπ (hf a (Finset.mem_insert_self a s)) (α a),
      ih (fun c hc' => hf c (Finset.mem_insert_of_mem hc'))]

theorem log_coordinate_mem_monomials {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hCd : SncCoordinates Cd) (i : Fin Cd.r) : ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.monomials π R := by
  have hsub : π R ⊆ R :=
    (F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hX.1) hX.2 hR).1
  obtain ⟨he, -, -, -, hrad⟩ :=
    F.snc_log_coordinates.mem Cd (isEssentiallyFiniteType_of_mem F.normal_variety hX.1 hR) hCd
  have heR : ∀ j, ((Cd.e j : Kˣ) : K) ∈ R := by
    intro j
    have h := he j
    unfold _root_.Desingularization.LogRegularModels.nonUnits at h
    exact h.1
  rw [pb_mono]
  refine ⟨heR i, Units.ne_zero _, fun x hx => ?_⟩
  have hx' : x ∈ _root_.Desingularization.LogRegularModels.radical R (π R) :=
    pb_mem_rad.2 ⟨hsub hx, 1, by rw [pow_one]; exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.subset_spanIn R (π R) hx⟩
  rw [hrad] at hx'
  obtain ⟨hxR, n, hn⟩ := pb_mem_rad.1 hx'
  obtain ⟨a, ha, ha'⟩ := pb_mem_span1.1 hn
  refine pb_mem_rad.2 ⟨hxR, n, pb_mem_span1.2 ⟨a * ∏ j ∈ Finset.univ.erase i, ((Cd.e j : Kˣ) : K),
    R.mul_mem ha (Subalgebra.prod_mem R fun j _ => heR j), ?_⟩⟩
  rw [ha', mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem exists_monomial_generator {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hJi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X)
    (hP : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R) (hM : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R) : ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π R, J R = _root_.Desingularization.LogRegularModels.spanIn R {g} := by
  have hloc := isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hX.1 hR
  obtain ⟨g₀, hg₀⟩ := hP
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ :=
    F.coherent_ideals.at_pt (isOpenSubspace_self F.normal_variety hX.1) hJi hR
  have hfJ : f ∈ J R := by rw [hT]; exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.subset_spanIn R T hfT
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    rw [hg₀] at hfJ
    obtain ⟨a, -, rfl⟩ := pb_mem_span1.1 hfJ
    exact hf0 (mul_zero a)
  have hM' : J R = _root_.Desingularization.LogRegularModels.spanIn R (J R ∩ _root_.Desingularization.LogRegularModels.monomials π R) := hM
  obtain ⟨t, ⟨-, htm⟩, -, ht⟩ := F.subalgebra_spectrum.gen_of_princ hloc hg₀0 (hM'.symm.trans hg₀)
  exact ⟨t, htm, hM'.trans ht⟩

theorem eq_of_mem_spec_dvr {ζ ξ : Subalgebra k K} [IsDiscreteValuationRing ζ] (hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ζ) (hξ : ξ ∈ _root_.Desingularization.LogRegularModels.spec ζ)
    {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ) (hf0 : f ≠ 0) : ξ = ζ := by
  have hB := F.subalgebra_spectrum
  obtain ⟨-, -, -, -, hfrac, -, -⟩ := hB.pt hp
  have hζξ : ζ ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec hξ
  obtain ⟨P, hPp, hPu, hξeq, -⟩ := hB.atPrime hζξ hξ
  have hfξ := hf
  unfold _root_.Desingularization.LogRegularModels.nonUnits at hfξ
  rcases eq_or_ne P ⊥ with hP0 | hP0
  · exfalso
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := ζ) f
    change (a : K) / (b : K) = f at hab
    have hb0 : (b : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hb (Subtype.ext h)
    have ha0 : (a : K) ≠ 0 := by
      intro h
      rw [h, zero_div] at hab
      exact hf0 hab.symm
    have hunit : ∀ c : ζ, (c : K) ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn ξ (c : K) := by
      intro c hc
      by_contra hcu
      have hcP := (hPu c).2 hcu
      rw [hP0, Ideal.mem_bot] at hcP
      exact hc (by rw [hcP]; rfl)
    apply hfξ.2
    rw [← hab, div_eq_mul_inv]
    exact pb_iu_mul (hunit a ha0) (pb_iu_inv (hunit b hb0))
  · have hmax : P = IsLocalRing.maximalIdeal ζ :=
      IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal hPp hP0)
    subst hmax
    rw [hξeq]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      refine Set.union_subset subset_rfl ?_
      rintro x ⟨b, hbP, rfl⟩
      have hbu : IsUnit b := by
        by_contra h
        exact hbP ((IsLocalRing.mem_maximalIdeal b).2 (mem_nonunits_iff.2 h))
      have h2 := (hB.isU_iff b).2 hbu
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h2
      exact h2.2.2
    · intro x hx
      exact Algebra.subset_adjoin (Or.inl hx)

theorem eq_of_boundaryComponents_le {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π)
    (hη : η ∈ boundaryComponents X π) (h : ξ ≤ η) : η = ξ := by
  obtain ⟨hξX, hξc⟩ := hξ
  obtain ⟨hηX, hηc⟩ := hη
  have hsnc := hX.4 ξ hξX
  unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hsnc
  obtain ⟨Cd, hCd⟩ := hsnc
  obtain ⟨i, hi1, hi2, hi3⟩ := exists_log_coordinate_of_component F hX hξX Cd hCd ⟨hηX, hηc⟩ h
  obtain ⟨j, hj1, hj2, -⟩ := exists_log_coordinate_of_component F hX hξX Cd hCd ⟨hξX, hξc⟩ le_rfl
  have hij : i = j := by
    by_contra hne
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e i : K) := pb_iu_mono (hj2 i hne) h
    have hpη := isPoint_of_mem F.normal_variety hX.1 hηX
    have h1 := ord_log_coordinate F Cd.e i hi3 hi2 i
    rw [if_pos rfl] at h1
    have h2 := ord_unit_mul F hpη hηc hu 1
    rw [mul_one, ord_one hηc] at h2
    rw [h2] at h1
    exact absurd h1 (by norm_num)
  subst hij
  have hloc := isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hX.1 hξX
  have hξs : ξ ∈ _root_.Desingularization.LogRegularModels.spec ξ := F.subalgebra_spectrum.self hloc
  have hηs : η ∈ _root_.Desingularization.LogRegularModels.spec ξ := (F.normal_variety.gen hX.1 hξX).2 ⟨hηX, h⟩
  exact (eq_of_closureIdeal_eq F hξs hηs (hj1.trans hi1.symm)).symm

theorem pullback_principal_monomial {X X' : _root_.Desingularization.LogRegularModels.Model k K} {π C J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hX'v : _root_.Desingularization.LogRegularModels.IsNormalVariety X')
    (hO : ∀ R' ∈ X', ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R) (hCsub : ∀ R ∈ X, C R ⊆ R) (hJi : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J)
    (hJ : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal X' (_root_.Desingularization.LogRegularModels.pullback X J) ∧ ∀ R' ∈ X', ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R ∧ ∃ g ∈ _root_.Desingularization.LogRegularModels.monomials π R, J R = _root_.Desingularization.LogRegularModels.spanIn R {g} ∧
      _root_.Desingularization.LogRegularModels.pullback X J R' = _root_.Desingularization.LogRegularModels.spanIn R' {g} ∧ g ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) R' ∧
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J) R' ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X J) R' := by
  have hB := F.subalgebra_spectrum
  have hV := F.normal_variety
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices.isIdealSheaf_pullback F.coherent_ideals hX.1 hX'v hO hJi, fun R' hR' => ?_⟩
  obtain ⟨R, hR, hD⟩ := hO R' hR'
  obtain ⟨g, hgm, hgJ⟩ := exists_monomial_generator F hX hJi hR (hJ R hR).1 (hJ R hR).2
  have hloc' := isLocalSubalgebra_of_mem hB hV hX'v hR'
  have hpb : ∀ I : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.pullback X I R' = _root_.Desingularization.LogRegularModels.spanIn R' (I R) := by
    intro I
    unfold _root_.Desingularization.LogRegularModels.pullback
    congr 1
    ext f
    constructor
    · rintro ⟨R₂, hR₂, hD₂, hf⟩
      rwa [hV.dom_eq hX.1 hR₂ hR hloc' hD₂ hD] at hf
    · intro hf
      exact ⟨R, hR, hD, hf⟩
  have hD' := hD
  unfold _root_.Desingularization.LogRegularModels.Dominates at hD'
  have hRR' : R ≤ R' := hD'.1
  have hkey : _root_.Desingularization.LogRegularModels.pullback X J R' = _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
    rw [hpb J, hgJ, Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn_of_le hRR']
  have hgm' := pb_mono.1 hgm
  have hgR' : g ∈ R' := hRR' hgm'.1
  have hmono : g ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) R' := by
    rw [pb_mono]
    refine ⟨hgR', hgm'.2.1, ?_⟩
    rw [hpb]
    simp only [mulIdeal]
    rw [Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn_of_le hRR']
    have hsub : {f | ∃ a ∈ π R, ∃ b ∈ C R, f = a * b} ⊆ _root_.Desingularization.LogRegularModels.radical R' {g} := by
      rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨haR, n, hn⟩ := pb_mem_rad.1 (hgm'.2.2 ha)
      obtain ⟨c, hc, hc'⟩ := pb_mem_span1.1 hn
      have hbR : b ∈ R := hCsub R hR hb
      exact pb_mem_rad.2 ⟨hRR' (R.mul_mem haR hbR), n, pb_mem_span1.2
        ⟨c * b ^ n, hRR' (R.mul_mem hc (R.pow_mem hbR n)), by rw [mul_pow, hc']; ring⟩⟩
    intro x hx
    rw [← Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_rad (Set.singleton_subset_iff.2 hgR')]
    exact Submodule.span_mono hsub hx
  refine ⟨R, hR, hD, g, hgm, hgJ, hkey, hmono, ⟨g, hkey⟩, ?_⟩
  show _root_.Desingularization.LogRegularModels.pullback X J R' =
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.pullback X J R' ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) R')
  rw [hkey]
  apply Set.Subset.antisymm
  · intro x hx
    exact Submodule.span_mono
      (Set.singleton_subset_iff.2 (show g ∈ _root_.Desingularization.LogRegularModels.spanIn R' {g} ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) R' from
        ⟨Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.subset_spanIn R' {g} (Set.mem_singleton g), hmono⟩)) hx
  · intro x hx
    rw [← Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn R' {g}]
    exact Submodule.span_mono Set.inter_subset_left hx

end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
