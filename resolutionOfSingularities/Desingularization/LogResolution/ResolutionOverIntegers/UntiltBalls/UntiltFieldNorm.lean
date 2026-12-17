import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) (ξ : WittVector p O)

theorem untiltRingNorm_mk (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = untiltNorm V ξ x := by
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := hN ξ hξ
  unfold untiltRingNorm
  apply hcong
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

theorem isDomain (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) : IsDomain (UntiltRing V ξ) := by
  obtain ⟨-, hmul, -, -, hzero, -, -, -, -, hunit, -⟩ := hN ξ hξ
  apply (Ideal.Quotient.isDomain_iff_prime _).mpr
  refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : WittVector p O) ∈ Ideal.span {ξ} := htop ▸ Submodule.mem_top
    have h2 := (hzero 1).mpr h1
    rw [hunit 1 isUnit_one] at h2
    exact one_ne_zero h2
  · intro x y hxy
    have h3 := (hzero _).mpr hxy
    rw [hmul] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exact Or.inl ((hzero x).mp h)
    · exact Or.inr ((hzero y).mp h)

theorem untiltRingNorm_mul (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x y : UntiltRing V ξ) :
    untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, untiltRingNorm_mk V ξ hN hξ, untiltRingNorm_mk V ξ hN hξ, untiltRingNorm_mk V ξ hN hξ]
  exact (hN ξ hξ).2.1 a b

theorem untiltRingNorm_add_le_max (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x y : UntiltRing V ξ) :
    untiltRingNorm V ξ (x + y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, untiltRingNorm_mk V ξ hN hξ, untiltRingNorm_mk V ξ hN hξ, untiltRingNorm_mk V ξ hN hξ]
  exact (hN ξ hξ).2.2.1 a b

theorem untiltRingNorm_eq_zero_iff (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) :
    untiltRingNorm V ξ x = 0 ↔ x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V ξ hN hξ, Ideal.Quotient.eq_zero_iff_mem]
  exact (hN ξ hξ).2.2.2.2.1 a

theorem untiltRingNorm_ne_zero (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) {x : UntiltRing V ξ} (hx : x ≠ 0) :
    untiltRingNorm V ξ x ≠ 0 := fun h => hx ((untiltRingNorm_eq_zero_iff V ξ hN hξ x).mp h)

theorem untiltRingNorm_pos (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) {x : UntiltRing V ξ} (hx : x ≠ 0) :
    0 < untiltRingNorm V ξ x := pos_iff_ne_zero.mpr (untiltRingNorm_ne_zero V ξ hN hξ hx)

theorem untiltRingNorm_one (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) : untiltRingNorm V ξ 1 = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), untiltRingNorm_mk V ξ hN hξ]
  exact (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem untiltRingNorm_le_one (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) : untiltRingNorm V ξ x ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V ξ hN hξ]
  exact (hN ξ hξ).2.2.2.2.2.1 a

theorem exists_eq_mul_of_untiltRingNorm_le (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x y : UntiltRing V ξ)
    (h : untiltRingNorm V ξ x ≤ untiltRingNorm V ξ y) : ∃ c, x = y * c := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [untiltRingNorm_mk V ξ hN hξ, untiltRingNorm_mk V ξ hN hξ] at h
  obtain ⟨c, hc⟩ := (hN ξ hξ).2.2.2.2.2.2.2.1 a b h
  refine ⟨Ideal.Quotient.mk _ c, ?_⟩
  rw [← map_mul, Ideal.Quotient.eq]
  exact hc

theorem isUnit_algebraMap_of_ne_zero (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) {b : UntiltRing V ξ} (hb : b ≠ 0) :
    IsUnit (algebraMap (UntiltRing V ξ) (UntiltField V ξ) b) := by
  have := isDomain V ξ hN hξ
  exact IsLocalization.map_units (UntiltField V ξ) (⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩ :
    nonZeroDivisors (UntiltRing V ξ))

theorem exists_mul_algebraMap_eq (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) :
    ∃ a b : UntiltRing V ξ, b ≠ 0 ∧ z * algebraMap _ _ b = algebraMap _ _ a := by
  have := isDomain V ξ hN hξ
  exact ⟨_, _, nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).2.2,
    IsLocalization.sec_spec (nonZeroDivisors (UntiltRing V ξ)) z⟩

theorem untiltFieldNorm_eq_div (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) (a b : UntiltRing V ξ) (hb : b ≠ 0)
    (h : z * algebraMap _ _ b = algebraMap _ _ a) : untiltFieldNorm V ξ z = untiltRingNorm V ξ a / untiltRingNorm V ξ b := by
  have := isDomain V ξ hN hξ
  have hs := IsLocalization.sec_spec (nonZeroDivisors (UntiltRing V ξ)) z
  have hs2 : ((IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).2 : UntiltRing V ξ) ≠ 0 :=
    nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).2.2
  have key : a * (IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).2 =
      (IsLocalization.sec (nonZeroDivisors (UntiltRing V ξ)) z).1 * b := by
    apply IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)
    rw [map_mul, map_mul, ← h, ← hs]
    ring
  unfold untiltFieldNorm
  rw [div_eq_div_iff (untiltRingNorm_ne_zero V ξ hN hξ hs2) (untiltRingNorm_ne_zero V ξ hN hξ hb),
    ← untiltRingNorm_mul V ξ hN hξ, ← untiltRingNorm_mul V ξ hN hξ, key]

theorem untiltFieldNorm_algebraMap (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) :
    untiltFieldNorm V ξ (algebraMap _ _ x) = untiltRingNorm V ξ x := by
  have := isDomain V ξ hN hξ
  rw [untiltFieldNorm_eq_div V ξ hN hξ _ x 1 one_ne_zero (by rw [map_one, mul_one]), untiltRingNorm_one V ξ hN hξ,
    div_one]

theorem untiltFieldNorm_mul (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (z₁ z₂ : UntiltField V ξ) :
    untiltFieldNorm V ξ (z₁ * z₂) = untiltFieldNorm V ξ z₁ * untiltFieldNorm V ξ z₂ := by
  have := isDomain V ξ hN hξ
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := exists_mul_algebraMap_eq V ξ hN hξ z₁
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := exists_mul_algebraMap_eq V ξ hN hξ z₂
  have h : z₁ * z₂ * algebraMap _ _ (b₁ * b₂) = algebraMap _ _ (a₁ * a₂) := by
    rw [map_mul, map_mul, ← h₁, ← h₂]; ring
  rw [untiltFieldNorm_eq_div V ξ hN hξ _ _ _ (mul_ne_zero hb₁ hb₂) h, untiltFieldNorm_eq_div V ξ hN hξ _ _ _ hb₁ h₁,
    untiltFieldNorm_eq_div V ξ hN hξ _ _ _ hb₂ h₂, untiltRingNorm_mul V ξ hN hξ, untiltRingNorm_mul V ξ hN hξ,
    mul_div_mul_comm]

theorem untiltFieldNorm_add_le_max (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (z₁ z₂ : UntiltField V ξ) :
    untiltFieldNorm V ξ (z₁ + z₂) ≤ max (untiltFieldNorm V ξ z₁) (untiltFieldNorm V ξ z₂) := by
  have := isDomain V ξ hN hξ
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := exists_mul_algebraMap_eq V ξ hN hξ z₁
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := exists_mul_algebraMap_eq V ξ hN hξ z₂
  have h : (z₁ + z₂) * algebraMap _ _ (b₁ * b₂) = algebraMap _ _ (a₁ * b₂ + a₂ * b₁) := by
    rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring
  rw [untiltFieldNorm_eq_div V ξ hN hξ _ _ _ (mul_ne_zero hb₁ hb₂) h, untiltFieldNorm_eq_div V ξ hN hξ _ _ _ hb₁ h₁,
    untiltFieldNorm_eq_div V ξ hN hξ _ _ _ hb₂ h₂]
  have p₁ := untiltRingNorm_pos V ξ hN hξ hb₁
  have p₂ := untiltRingNorm_pos V ξ hN hξ hb₂
  have hu := untiltRingNorm_add_le_max V ξ hN hξ (a₁ * b₂) (a₂ * b₁)
  rw [untiltRingNorm_mul V ξ hN hξ, untiltRingNorm_mul V ξ hN hξ] at hu
  rw [untiltRingNorm_mul V ξ hN hξ, div_le_iff₀ (mul_pos p₁ p₂),
    max_mul_of_nonneg _ _ (by positivity)]
  have e₁ : untiltRingNorm V ξ a₁ / untiltRingNorm V ξ b₁ * (untiltRingNorm V ξ b₁ * untiltRingNorm V ξ b₂) =
      untiltRingNorm V ξ a₁ * untiltRingNorm V ξ b₂ := by
    field_simp
  have e₂ : untiltRingNorm V ξ a₂ / untiltRingNorm V ξ b₂ * (untiltRingNorm V ξ b₁ * untiltRingNorm V ξ b₂) =
      untiltRingNorm V ξ a₂ * untiltRingNorm V ξ b₁ := by
    field_simp
  rw [e₁, e₂]
  exact hu

theorem untiltFieldNorm_eq_zero_iff (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) :
    untiltFieldNorm V ξ z = 0 ↔ z = 0 := by
  have := isDomain V ξ hN hξ
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq V ξ hN hξ z
  rw [untiltFieldNorm_eq_div V ξ hN hξ _ _ _ hb h, div_eq_zero_iff, untiltRingNorm_eq_zero_iff V ξ hN hξ,
    untiltRingNorm_eq_zero_iff V ξ hN hξ, or_iff_left hb]
  constructor
  · rintro rfl
    rw [map_zero] at h
    exact (isUnit_algebraMap_of_ne_zero V ξ hN hξ hb).mul_left_eq_zero.mp h
  · rintro rfl
    rw [zero_mul] at h
    exact (IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)) (by rw [← h, map_zero])

theorem untiltFieldNorm_le_one_iff (hN : UntiltNormIsValuation V) (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) :
    untiltFieldNorm V ξ z ≤ 1 ↔ ∃ x : UntiltRing V ξ, algebraMap _ _ x = z := by
  have := isDomain V ξ hN hξ
  constructor
  · intro hz
    obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq V ξ hN hξ z
    rw [untiltFieldNorm_eq_div V ξ hN hξ _ _ _ hb h, div_le_one₀ (untiltRingNorm_pos V ξ hN hξ hb)] at hz
    obtain ⟨c, rfl⟩ := exists_eq_mul_of_untiltRingNorm_le V ξ hN hξ a b hz
    refine ⟨c, ?_⟩
    rw [map_mul, mul_comm (algebraMap _ _ b)] at h
    exact ((isUnit_algebraMap_of_ne_zero V ξ hN hξ hb).mul_left_inj.mp h).symm
  · rintro ⟨x, rfl⟩
    rw [untiltFieldNorm_algebraMap V ξ hN hξ]
    exact untiltRingNorm_le_one V ξ hN hξ x

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm in
theorem untiltFieldIsValued_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) : UntiltFieldIsValued V := by
  intro ξ hξ
  exact ⟨untiltRingNorm_mk V ξ hN hξ, isDomain V ξ hN hξ, untiltFieldNorm_mul V ξ hN hξ, untiltFieldNorm_add_le_max V ξ hN hξ,
    untiltFieldNorm_eq_zero_iff V ξ hN hξ, untiltFieldNorm_algebraMap V ξ hN hξ, untiltFieldNorm_le_one_iff V ξ hN hξ⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
