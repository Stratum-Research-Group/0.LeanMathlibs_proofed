import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenamingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isFractionSubalgebra_adjoin_of_adjoin_eq_top {S : Set K} (h : IntermediateField.adjoin k S = ⊤) : IsFractionSubalgebra (Algebra.adjoin vk.integer S) := by
  intro x
  have hle : IntermediateField.adjoin k S ≤ fractionIntermediateField (Algebra.adjoin vk.integer S) :=
    IntermediateField.adjoin_le_iff.2 fun s hs =>
      ⟨s, Algebra.subset_adjoin hs, 1, Subalgebra.one_mem _, one_ne_zero, (div_one s).symm⟩
  exact hle (by rw [h]; exact IntermediateField.mem_top)

theorem pow_add_mul_mem_of_pow_mul_mem {B : Subalgebra vk.integer K} {p y : K} (hp : p ∈ B) {n : ℕ} (h : p ^ n * y ∈ B) (m : ℕ) :
    p ^ (n + m) * y ∈ B := by
  rw [pow_add, mul_comm (p ^ n), mul_assoc]
  exact B.mul_mem (B.pow_mem hp m) h

theorem exists_pow_mul_mem_of_mem_adjoin {B : Subalgebra vk.integer K} {T : Set K} {p : K} (hp : p ∈ B)
    (hT : ∀ g ∈ T, ∃ n : ℕ, p ^ n * g ∈ B) : ∀ y ∈ Algebra.adjoin vk.integer ((B : Set K) ∪ T), ∃ n : ℕ, p ^ n * y ∈ B := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
    · exact hT x hx
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact B.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [mul_add]
    refine B.add_mem (pow_add_mul_mem_of_pow_mul_mem hp hn m) ?_
    rw [add_comm]
    exact pow_add_mul_mem_of_pow_mul_mem hp hm n
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [pow_add, show p ^ n * p ^ m * (x * y) = (p ^ n * x) * (p ^ m * y) by ring]
    exact B.mul_mem hn hm

theorem isLocalizationOf_trans_of_pow_mul_mem {A R S : Subalgebra vk.integer K} {p : K} {T : Set K} (hp : p ∈ A) (hpS : IsUnitIn S p)
    (hT : ∀ g ∈ T, ∃ n : ℕ, p ^ n * g ∈ A) (h1 : IsLocalizationOf (Algebra.adjoin vk.integer ((A : Set K) ∪ T)) R)
    (h2 : IsLocalizationOf R S) : IsLocalizationOf A S := by
  have hAR : A ≤ R := le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) h1.1
  refine ⟨le_trans hAR h2.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h2.2 x hx
  obtain ⟨a1, ha1, a2, ha2, ha2u, rfl⟩ := h1.2 a ha
  obtain ⟨b1, hb1, b2, hb2, hb2u, rfl⟩ := h1.2 b hb
  obtain ⟨n1, hn1⟩ := exists_pow_mul_mem_of_mem_adjoin hp hT a1 ha1
  obtain ⟨n2, hn2⟩ := exists_pow_mul_mem_of_mem_adjoin hp hT a2 ha2
  obtain ⟨n3, hn3⟩ := exists_pow_mul_mem_of_mem_adjoin hp hT b1 hb1
  obtain ⟨n4, hn4⟩ := exists_pow_mul_mem_of_mem_adjoin hp hT b2 hb2
  set N := n1 + n2 + n3 + n4
  have e1 : p ^ N * a1 ∈ A := by
    have := pow_add_mul_mem_of_pow_mul_mem hp hn1 (n2 + n3 + n4)
    rwa [show n1 + (n2 + n3 + n4) = N by simp [N]; ring] at this
  have e2 : p ^ N * a2 ∈ A := by
    have := pow_add_mul_mem_of_pow_mul_mem hp hn2 (n1 + n3 + n4)
    rwa [show n2 + (n1 + n3 + n4) = N by simp [N]; ring] at this
  have e3 : p ^ N * b1 ∈ A := by
    have := pow_add_mul_mem_of_pow_mul_mem hp hn3 (n1 + n2 + n4)
    rwa [show n3 + (n1 + n2 + n4) = N by simp [N]; ring] at this
  have e4 : p ^ N * b2 ∈ A := by
    have := pow_add_mul_mem_of_pow_mul_mem hp hn4 (n1 + n2 + n3)
    rwa [show n4 + (n1 + n2 + n3) = N by simp [N]; ring] at this
  have hb2n : b2 ≠ 0 := hb2u.2.1
  have ha2n : a2 ≠ 0 := ha2u.2.1
  have hbn : b1 / b2 ≠ 0 := hbu.2.1
  have hb1n : b1 ≠ 0 := fun h => hbn (by rw [h, zero_div])
  have hpn : p ≠ 0 := hpS.2.1
  have hb1S : IsUnitIn S b1 := by
    have : b1 = b1 / b2 * b2 := by field_simp
    rw [this]
    exact isUnitIn_mul hbu (isUnitIn_mono h2.1 hb2u)
  refine ⟨p ^ N * a1 * (p ^ N * b2), A.mul_mem e1 e4, p ^ N * a2 * (p ^ N * b1), A.mul_mem e2 e3, ?_, ?_⟩
  · exact isUnitIn_mul (isUnitIn_mul (isUnitIn_pow hpS N) (isUnitIn_mono h2.1 ha2u)) (isUnitIn_mul (isUnitIn_pow hpS N) hb1S)
  · field_simp

theorem isLocalizationOf_adjoin_image_union {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {A R : Subalgebra vk.integer K}
    (h : IsLocalizationOf A R) (E : Set K') :
    IsLocalizationOf (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ E)) (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E)) := by
  set A' := Algebra.adjoin vk.integer (i '' (A : Set K) ∪ E)
  set B := Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E)
  have hAB : A' ≤ B := Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h.1))
  refine ⟨hAB, ?_⟩
  let S : Subalgebra vk.integer K' :=
    { carrier := {x | ∃ a ∈ A', ∃ b ∈ A', IsUnitIn B b ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbu, rfl⟩ ⟨a', ha', b', hb', hbu', rfl⟩
        exact ⟨a * a', A'.mul_mem ha ha', b * b', A'.mul_mem hb hb', isUnitIn_mul hbu hbu', by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbu, rfl⟩ ⟨a', ha', b', hb', hbu', rfl⟩
        exact ⟨a * b' + b * a', A'.add_mem (A'.mul_mem ha hb') (A'.mul_mem hb ha'), b * b', A'.mul_mem hb hb',
          isUnitIn_mul hbu hbu', by rw [div_add_div _ _ hbu.2.1 hbu'.2.1]⟩
      algebraMap_mem' := fun c => ⟨algebraMap vk.integer K' c, A'.algebraMap_mem c, 1, A'.one_mem, isUnitIn_one B, by rw [div_one]⟩ }
  have hBS : B ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro e (⟨r, hr, rfl⟩ | he)
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h.2 r hr
      refine ⟨i a, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), i b, Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩),
        ⟨Algebra.subset_adjoin (Or.inl ⟨b, h.1 hb, rfl⟩), by simpa using hbu.2.1, ?_⟩, by rw [map_div₀]⟩
      rw [← map_inv₀]
      exact Algebra.subset_adjoin (Or.inl ⟨b⁻¹, hbu.2.2, rfl⟩)
    · exact ⟨e, Algebra.subset_adjoin (Or.inr he), 1, A'.one_mem, isUnitIn_one B, by rw [div_one]⟩
  intro x hx
  exact hBS hx

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
