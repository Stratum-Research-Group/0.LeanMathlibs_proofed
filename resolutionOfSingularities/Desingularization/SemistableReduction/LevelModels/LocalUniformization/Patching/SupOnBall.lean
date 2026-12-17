import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogOrderNumericalProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem sum_mem_and_toFun_sum_mul_le_of_hasCenter {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {ι : Type*} (s : Finset ι) (x : ι → K)
    {c B : ℝ} (hc0 : 0 ≤ c) (hB : 0 ≤ B) (h : ∀ i ∈ s, x i ∈ R ∧ w.v (x i) * c ≤ B) :
    (∑ i ∈ s, x i) ∈ R ∧ w.v (∑ i ∈ s, x i) * c ≤ B := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact ⟨zero_mem _, by rw [toFun_zero hc, zero_mul]; exact hB⟩
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨h3, h4⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨add_mem h3 h1, ?_⟩
    have := w.add _ (hc.1 h3) _ (hc.1 h1)
    calc w.v (x a + ∑ i ∈ s, x i) * c ≤ max (w.v (x a)) (w.v (∑ i ∈ s, x i)) * c :=
          mul_le_mul_of_nonneg_right this hc0
      _ = max (w.v (x a) * c) (w.v (∑ i ∈ s, x i) * c) := max_mul_of_nonneg _ _ hc0
      _ ≤ B := max_le h4 h2

theorem degree_le_of_add_eq {σ : Type} {d d₁ d₂ : σ →₀ ℕ} (hp : d₁ + d₂ = d) :
    Finsupp.degree d₁ ≤ Finsupp.degree d := by
  rw [← hp, map_add]; exact Nat.le_add_right _ _

theorem coeff_mul_mem_and_toFun_mul_pow_le {σ : Type} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {P U : MvPowerSeries σ K}
    (hP : HasCoeffsIn (R : Set K) P) (hU : HasCoeffsIn (R : Set K) U) {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (d : σ →₀ ℕ) (h : ∀ d₁ d₂, d₁ + d₂ = d → w.v (coeff d₁ P) * r ^ Finsupp.degree d₁ ≤ B) :
    coeff d (P * U) ∈ R ∧ w.v (coeff d (P * U)) * r ^ Finsupp.degree d ≤ B := by
  classical
  rw [coeff_mul]
  refine sum_mem_and_toFun_sum_mul_le_of_hasCenter hc _ _ (pow_nonneg hr0 _) hB fun p hp => ⟨mul_mem (hP _) (hU _), ?_⟩
  have hd' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [w.mul _ (hc.1 (hP _)) _ (hc.1 (hU _)), ← hd', map_add, pow_add]
  have h1 := h p.1 p.2 hd'
  have h2 : w.v (coeff p.2 U) ≤ 1 := (hc.2 _ (hU _)).1
  have h3 : r ^ Finsupp.degree p.2 ≤ 1 := pow_le_one₀ hr0 hr1
  have h4 := w.nonneg (coeff p.2 U)
  have h7 : 0 ≤ r ^ Finsupp.degree p.2 := pow_nonneg hr0 _
  calc w.v (coeff p.1 P) * w.v (coeff p.2 U) * (r ^ Finsupp.degree p.1 * r ^ Finsupp.degree p.2)
      = (w.v (coeff p.1 P) * r ^ Finsupp.degree p.1) * (w.v (coeff p.2 U) * r ^ Finsupp.degree p.2) := by ring
    _ ≤ B * 1 := mul_le_mul h1 (mul_le_one₀ h2 h7 h3) (mul_nonneg h4 h7) hB
    _ = B := mul_one B

theorem le_of_forall_mul_pow_le {a t : ℝ} (N : ℕ) (h : ∀ r : ℝ, 0 ≤ r → r < 1 → a * r ^ N ≤ t) : a ≤ t := by
  have hc : Filter.Tendsto (fun r : ℝ => a * r ^ N) (nhdsWithin 1 (Set.Iio 1)) (nhds (a * 1 ^ N)) :=
    ((continuous_const.mul (continuous_pow N)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, mul_one] at hc
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact h r hr.1.le hr.2

theorem maxCoeff_supOnBall_properties_of_attained {σ : Type} (P : Set K) (a : K → (σ →₀ ℕ) → ℝ) (ha : ∀ f d, 0 ≤ a f d) (D : ℕ → ℝ) (B : ℝ → ℝ)
    (hD : ∀ n, (∀ f ∈ P, ∀ d, Finsupp.degree d ≤ n → a f d ≤ D n) ∧
      ∃ f ∈ P, ∃ d, Finsupp.degree d ≤ n ∧ a f d = D n)
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → (∀ f ∈ P, ∀ d, a f d * r ^ Finsupp.degree d ≤ B r) ∧
      ∃ f ∈ P, ∃ d, a f d * r ^ Finsupp.degree d = B r) :
    Monotone D ∧ (∀ n, D n ≤ B 1) ∧ B 0 = D 0 ∧
    (∀ r, 0 ≤ r → r ≤ 1 → (∀ n, D n * r ^ n ≤ B r) ∧ ∃ n, D n * r ^ n = B r) ∧
    (∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 → B r ≤ B r') ∧
    (∀ t, (∀ r, 0 ≤ r → r < 1 → B r ≤ t) → B 1 ≤ t) := by
  have D0 : ∀ n, 0 ≤ D n := fun n => by
    obtain ⟨f, -, d, -, e⟩ := (hD n).2; rw [← e]; exact ha f d
  refine ⟨fun n m hnm => ?_, fun n => ?_, ?_, fun r hr0 hr1 => ⟨fun n => ?_, ?_⟩, fun r r' hr0 hrr hr1 => ?_,
    fun t ht => ?_⟩
  · obtain ⟨f, hf, d, hd, e⟩ := (hD n).2
    rw [← e]; exact (hD m).1 f hf d (hd.trans hnm)
  · obtain ⟨f, hf, d, -, e⟩ := (hD n).2
    have := (hB 1 zero_le_one le_rfl).1 f hf d
    rw [one_pow, mul_one] at this
    rw [← e]; exact this
  · apply le_antisymm
    · obtain ⟨f, hf, d, e⟩ := (hB 0 le_rfl zero_le_one).2
      rw [← e]
      by_cases hd : Finsupp.degree d = 0
      · rw [hd, pow_zero, mul_one]; exact (hD 0).1 f hf d hd.le
      · rw [zero_pow hd, mul_zero]; exact D0 0
    · obtain ⟨f, hf, d, hd, e⟩ := (hD 0).2
      have := (hB 0 le_rfl zero_le_one).1 f hf d
      rw [Nat.le_zero.1 hd, pow_zero, mul_one] at this
      rw [← e]; exact this
  · obtain ⟨f, hf, d, hd, e⟩ := (hD n).2
    rw [← e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd) (ha f d)).trans
      ((hB r hr0 hr1).1 f hf d)
  · obtain ⟨f, hf, d, e⟩ := (hB r hr0 hr1).2
    refine ⟨Finsupp.degree d, le_antisymm ?_ ?_⟩
    · obtain ⟨f', hf', d', hd', e'⟩ := (hD (Finsupp.degree d)).2
      rw [← e']
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd') (ha f' d')).trans
        ((hB r hr0 hr1).1 f' hf' d')
    · rw [← e]
      exact mul_le_mul_of_nonneg_right ((hD _).1 f hf d le_rfl) (pow_nonneg hr0 _)
  · obtain ⟨f, hf, d, e⟩ := (hB r hr0 (hrr.trans hr1)).2
    rw [← e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrr _) (ha f d)).trans
      ((hB r' (hr0.trans hrr) hr1).1 f hf d)
  · obtain ⟨f, hf, d, e⟩ := (hB 1 zero_le_one le_rfl).2
    rw [one_pow, mul_one] at e
    rw [← e]
    exact le_of_forall_mul_pow_le (Finsupp.degree d) fun r hr0 hr1 =>
      ((hB r hr0 hr1.le).1 f hf d).trans (ht r hr0 hr1)

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogOrderNumericalProperties
