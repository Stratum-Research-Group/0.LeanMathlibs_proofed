import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartMembership
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
universe u

section

open Polynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway (𝔟 : Submodule A K) (f : K) : Subalgebra A (Localization.Away f) :=
  Algebra.adjoin A {x | ∃ g ∈ 𝔟, x = algebraMap K (Localization.Away f) g * IsLocalization.Away.invSelf f}

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_self_mul_invSelf (f : K) : algebraMap K (Localization.Away f) f * (IsLocalization.Away.invSelf f : Localization.Away f) = 1 :=
  IsLocalization.Away.mul_invSelf _

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift (f β : K) (e m : ℕ) :
    algebraMap K (Localization.Away f) β * (IsLocalization.Away.invSelf f : Localization.Away f) ^ e =
      algebraMap K (Localization.Away f) (β * f ^ m) * (IsLocalization.Away.invSelf f : Localization.Away f) ^ (e + m) := by
  rw [map_mul, map_pow, pow_add,
    show algebraMap K (Localization.Away f) β * algebraMap K (Localization.Away f) f ^ m *
        ((IsLocalization.Away.invSelf f : Localization.Away f) ^ e * (IsLocalization.Away.invSelf f : Localization.Away f) ^ m) =
      algebraMap K (Localization.Away f) β * (IsLocalization.Away.invSelf f : Localization.Away f) ^ e *
        (algebraMap K (Localization.Away f) f * (IsLocalization.Away.invSelf f : Localization.Away f)) ^ m by ring,
    _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_self_mul_invSelf, one_pow, mul_one]

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_eq_of_mem_blowupChartAlgebraAway (𝔟 : Submodule A K) {f : K} (hf : f ∈ 𝔟) {r : Localization.Away f} (hr : r ∈ _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f) :
    ∃ (e : ℕ) (β : K), β ∈ 𝔟 ^ e ∧
      r = algebraMap K (Localization.Away f) β * (IsLocalization.Away.invSelf f : Localization.Away f) ^ e := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨1, g, by rw [pow_one]; exact hg, by rw [pow_one]⟩
  | algebraMap a =>
    refine ⟨0, algebraMap A K a, ?_, ?_⟩
    · rw [pow_zero]; exact Submodule.mem_one.2 ⟨a, rfl⟩
    · rw [pow_zero, mul_one]; exact IsScalarTower.algebraMap_apply A K _ a
  | add x y _ _ hx hy =>
    obtain ⟨e, β, hβ, rfl⟩ := hx
    obtain ⟨e', β', hβ', rfl⟩ := hy
    refine ⟨e + e', β * f ^ e' + β' * f ^ e, ?_, ?_⟩
    · refine add_mem ?_ ?_
      · rw [pow_add]; exact Submodule.mul_mem_mul hβ (Submodule.pow_mem_pow _ hf e')
      · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hβ' (Submodule.pow_mem_pow _ hf e)
    · rw [map_add, add_mul, ← _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift f β e e', add_comm e e', ← _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift f β' e' e]
  | mul x y _ _ hx hy =>
    obtain ⟨e, β, hβ, rfl⟩ := hx
    obtain ⟨e', β', hβ', rfl⟩ := hy
    refine ⟨e + e', β * β', by rw [pow_add]; exact Submodule.mul_mem_mul hβ hβ', ?_⟩
    rw [map_mul, pow_add]; ring

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_blowupChartAlgebraAway (𝔟 : Submodule A K) (f : K) :
    ∀ (e : ℕ) (β : K), β ∈ 𝔟 ^ e →
      algebraMap K (Localization.Away f) β * (IsLocalization.Away.invSelf f : Localization.Away f) ^ e ∈ _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f := by
  intro e
  induction e with
  | zero =>
    intro β hβ
    rw [pow_zero] at hβ
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hβ
    rw [pow_zero, mul_one, ← IsScalarTower.algebraMap_apply A K]
    exact Subalgebra.algebraMap_mem _ a
  | succ e ih =>
    intro β hβ
    rw [pow_succ] at hβ
    refine Submodule.mul_induction_on (C := fun β => algebraMap K (Localization.Away f) β *
      (IsLocalization.Away.invSelf f : Localization.Away f) ^ (e + 1) ∈ _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f) hβ ?_ ?_
    · intro β₁ h₁ β₂ h₂
      have e1 : algebraMap K (Localization.Away f) (β₁ * β₂) * (IsLocalization.Away.invSelf f : Localization.Away f) ^ (e + 1) =
          (algebraMap K (Localization.Away f) β₁ * (IsLocalization.Away.invSelf f : Localization.Away f) ^ e) *
            (algebraMap K (Localization.Away f) β₂ * IsLocalization.Away.invSelf f) := by
        rw [map_mul, pow_succ]; ring
      rw [e1]
      exact Subalgebra.mul_mem _ (ih β₁ h₁) (Algebra.subset_adjoin ⟨β₂, h₂, rfl⟩)
    · intro x y hx hy; rw [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.isIntegral_blowupChartAlgebraAway_of_integral_over_pow (𝔟 : Submodule A K) (f : K) (k : ℕ) (x : K) (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔟 ^ k) x) :
    IsIntegral (_root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f)
      (algebraMap K (Localization.Away f) x * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k) := by
  obtain ⟨n, a, ha, he⟩ := hx
  have hmem : ∀ j, algebraMap K (Localization.Away f) (a j) *
      (IsLocalization.Away.invSelf f : Localization.Away f) ^ (k * j) ∈ _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f := fun j =>
    _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_blowupChartAlgebraAway 𝔟 f (k * j) (a j) (by rw [pow_mul]; exact ha j)
  refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation (fun j => (⟨_, hmem j⟩ : _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f)) (n := n) ?_
  have key := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.integral_equation_scale ((IsLocalization.Away.invSelf f : Localization.Away f) ^ k)
    (algebraMap K (Localization.Away f) x) n (fun j => algebraMap K (Localization.Away f) (a j))
  have h0 : algebraMap K (Localization.Away f) x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      algebraMap K (Localization.Away f) (a (i + 1)) * algebraMap K (Localization.Away f) x ^ (n - i) = 0 := by
    have := congrArg (algebraMap K (Localization.Away f)) he
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  beta_reduce at key
  rw [h0, mul_zero] at key
  rw [mul_comm (algebraMap K (Localization.Away f) x), ← key]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show algebraMap K (Localization.Away f) (a (i + 1)) * (IsLocalization.Away.invSelf f : Localization.Away f) ^ (k * (i + 1)) * _ = _
  rw [pow_mul]; ring

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_integral_over_pow_of_algebraMap_eq_zero (𝔟 : Submodule A K) {f : K} (hf : f ∈ 𝔟) (k : ℕ) (x1 : K) (n : ℕ) (γ : ℕ → K)
    (hγ : ∀ j, 1 ≤ j → j ≤ n + 1 → γ j ∈ 𝔟 ^ (k * j))
    (hw : algebraMap K (Localization.Away f) (x1 ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), γ (i + 1) * x1 ^ (n - i)) = 0) :
    ∃ (k' : ℕ) (x : K), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔟 ^ k') x ∧
      algebraMap K (Localization.Away f) x1 * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k =
        algebraMap K (Localization.Away f) x * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k' := by
  classical
  obtain ⟨⟨_, L0, rfl⟩, hL0⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) (Localization.Away f) _).1 hw
  simp only at hL0
  refine ⟨k + L0, f ^ L0 * x1,
    ⟨n, fun j => if 1 ≤ j ∧ j ≤ n + 1 then f ^ (L0 * j) * γ j else 0, fun j => ?_, ?_⟩, ?_⟩
  · dsimp only
    split_ifs with hj
    · rw [← pow_mul, show (k + L0) * j = L0 * j + k * j by ring, pow_add]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hf _) (hγ j hj.1 hj.2)
    · exact zero_mem _
  · have key := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.integral_equation_scale (f ^ L0) x1 n γ
    beta_reduce at key
    have hz : (f ^ L0) ^ (n + 1) *
        (x1 ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), γ (i + 1) * x1 ^ (n - i)) = 0 := by
      rw [pow_succ, mul_assoc, hL0, mul_zero]
    rw [hz] at key
    rw [← key]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    dsimp only
    rw [if_pos ⟨by omega, by omega⟩, ← pow_mul, mul_comm L0]
  · rw [map_mul, map_pow, pow_add,
      show algebraMap K (Localization.Away f) f ^ L0 * algebraMap K (Localization.Away f) x1 *
          ((IsLocalization.Away.invSelf f : Localization.Away f) ^ k * (IsLocalization.Away.invSelf f : Localization.Away f) ^ L0) =
        algebraMap K (Localization.Away f) x1 * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k *
          (algebraMap K (Localization.Away f) f * (IsLocalization.Away.invSelf f : Localization.Away f)) ^ L0 by ring,
      _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_self_mul_invSelf, one_pow, mul_one]

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_integral_over_pow_of_integral_equation (𝔟 : Submodule A K) {f : K} (hf : f ∈ 𝔟) (y : Localization.Away f) (n : ℕ) (c : ℕ → _root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f)
    (hc : y ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap (_root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f) (Localization.Away f) (c (i + 1)) * y ^ (n - i) = 0) :
    ∃ (k : ℕ) (x : K), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔟 ^ k) x ∧
      y = algebraMap K (Localization.Away f) x * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k := by
  classical
  have hrep : ∀ j, ∃ (e : ℕ) (β : K), β ∈ 𝔟 ^ e ∧
      ((c j : Localization.Away f)) = algebraMap K (Localization.Away f) β * (IsLocalization.Away.invSelf f : Localization.Away f) ^ e :=
    fun j => _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_eq_of_mem_blowupChartAlgebraAway 𝔟 hf (c j).2
  choose e β hβ hcβ using hrep
  set E := ∑ j ∈ Finset.range (n + 2), e j with hE
  have heE : ∀ j, j ≤ n + 1 → e j ≤ E := fun j hj =>
    Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have h1 : ∀ j, 1 ≤ j → j ≤ n + 1 → e j ≤ E * j := fun j hj0 hj =>
    le_trans (heE j hj) (Nat.le_mul_of_pos_right E (by omega))
  obtain ⟨m, x0, hy0⟩ := IsLocalization.Away.surj f y
  have hy : y = algebraMap K (Localization.Away f) x0 * (IsLocalization.Away.invSelf f : Localization.Away f) ^ m := by
    rw [← hy0, mul_assoc, ← mul_pow, _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_self_mul_invSelf, one_pow, mul_one]
  set F := algebraMap K (Localization.Away f) f with hF
  have hFu : F * (IsLocalization.Away.invSelf f : Localization.Away f) = 1 := _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_self_mul_invSelf f
  have hc2 : ∀ i ∈ Finset.range (n + 1), algebraMap (_root_.Desingularization.FunctorialResolution.KaehlerRank.blowupChartAlgebraAway 𝔟 f) (Localization.Away f) (c (i + 1)) =
      algebraMap K (Localization.Away f) (β (i + 1) * f ^ (E * (i + 1) - e (i + 1))) *
        (IsLocalization.Away.invSelf f : Localization.Away f) ^ (E * (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    show ((c (i + 1) : Localization.Away f)) = _
    rw [hcβ, _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mul_invSelf_pow_shift f (β (i + 1)) (e (i + 1)) (E * (i + 1) - e (i + 1)),
      Nat.add_sub_cancel' (h1 (i + 1) (by omega) (by omega))]
  have hc' : y ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      (algebraMap K (Localization.Away f) (β (i + 1) * f ^ (E * (i + 1) - e (i + 1))) *
        (IsLocalization.Away.invSelf f : Localization.Away f) ^ (E * (i + 1))) * y ^ (n - i) = 0 := by
    rw [← hc]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hc2 i hi]
  let γ : ℕ → K := fun j => β j * f ^ (E * j - e j) * f ^ (m * j)
  have hscale : ∀ (b : K) (j : ℕ), F ^ ((E + m) * j) * (algebraMap K (Localization.Away f) b *
      (IsLocalization.Away.invSelf f : Localization.Away f) ^ (E * j)) =
      algebraMap K (Localization.Away f) (b * f ^ (m * j)) := by
    intro b j
    rw [map_mul, map_pow, ← hF, add_mul, pow_add,
      show F ^ (E * j) * F ^ (m * j) * (algebraMap K (Localization.Away f) b * (IsLocalization.Away.invSelf f : Localization.Away f) ^ (E * j)) =
        algebraMap K (Localization.Away f) b * F ^ (m * j) * (F * (IsLocalization.Away.invSelf f : Localization.Away f)) ^ (E * j) by ring,
      hFu, one_pow, mul_one]
  set x1 := x0 * f ^ E with hx1
  have hdy : F ^ (E + m) * y = algebraMap K (Localization.Away f) x1 := by
    rw [hy, hx1, map_mul, map_pow, ← hF, pow_add,
      show F ^ E * F ^ m * (algebraMap K (Localization.Away f) x0 * (IsLocalization.Away.invSelf f : Localization.Away f) ^ m) =
        algebraMap K (Localization.Away f) x0 * F ^ E * (F * (IsLocalization.Away.invSelf f : Localization.Away f)) ^ m by ring,
      hFu, one_pow, mul_one]
  have hw : algebraMap K (Localization.Away f) (x1 ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      γ (i + 1) * x1 ^ (n - i)) = 0 := by
    have key := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.integral_equation_scale (F ^ (E + m)) y n
      (fun j => algebraMap K (Localization.Away f) (β j * f ^ (E * j - e j)) *
        (IsLocalization.Away.invSelf f : Localization.Away f) ^ (E * j))
    beta_reduce at key
    rw [hc', mul_zero] at key
    rw [← key, hdy, map_add, map_sum, map_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← pow_mul, hscale]
  have hγ : ∀ j, 1 ≤ j → j ≤ n + 1 → γ j ∈ 𝔟 ^ ((E + m) * j) := by
    intro j hj0 hj
    have hexp : (E + m) * j = e j + (E * j - e j) + m * j := by
      rw [add_mul, Nat.add_sub_cancel' (h1 j hj0 hj)]
    show β j * f ^ (E * j - e j) * f ^ (m * j) ∈ _
    rw [hexp, pow_add, pow_add]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (hβ j) (Submodule.pow_mem_pow _ hf _))
      (Submodule.pow_mem_pow _ hf _)
  obtain ⟨k', x, hx, heq⟩ := _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_integral_over_pow_of_algebraMap_eq_zero 𝔟 hf (E + m) x1 n γ hγ hw
  refine ⟨k', x, hx, ?_⟩
  rw [← heq, hx1, map_mul, map_pow, ← hF, hy, pow_add,
    show algebraMap K (Localization.Away f) x0 * F ^ E * ((IsLocalization.Away.invSelf f : Localization.Away f) ^ E *
        (IsLocalization.Away.invSelf f : Localization.Away f) ^ m) =
      algebraMap K (Localization.Away f) x0 * (IsLocalization.Away.invSelf f : Localization.Away f) ^ m *
        (F * (IsLocalization.Away.invSelf f : Localization.Away f)) ^ E by ring,
    hFu, one_pow, mul_one]

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_normalizedBlowupChartAway_iff (𝔟 : Submodule A K) {f : K} (hf : f ∈ 𝔟) (y : Localization.Away f) :
    y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 f ↔
      ∃ (k : ℕ) (x : K), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔟 ^ k) x ∧
        y = algebraMap K (Localization.Away f) x * (IsLocalization.Away.invSelf f : Localization.Away f) ^ k := by
  unfold _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  constructor
  · intro hy
    obtain ⟨n, c, hc⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_integral_equation_of_isIntegral hy
    exact _root_.Desingularization.FunctorialResolution.KaehlerRank.exists_integral_over_pow_of_integral_equation 𝔟 hf y n c hc
  · rintro ⟨k, x, hx, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.KaehlerRank.isIntegral_blowupChartAlgebraAway_of_integral_over_pow 𝔟 f k x hx

end

end Desingularization.FunctorialResolution.KaehlerRank.BlowupChartAlgebras
