import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ValuationSubalgebraDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_div {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p) (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb),
    (mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalSubalgebra_localizationAt {A : Subalgebra Λ K} {p : Ideal A} (hp : p.IsPrime) : IsLocalSubalgebra (localizationAt A p) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by have := p.add_mem h ha; simpa using this)
    have e : (1 : K) - (a : K) / b = ((b - a : A) : K) / b := by
      push_cast; rw [sub_div, div_self (coe_ne_zero_of_not_mem hb)]
    rw [e]; exact isUnitIn_div hp hba hb
  · left; exact isUnitIn_div hp ha hb

theorem mem_spec_iff_isLocalSubalgebra {D R : Subalgebra Λ K} :
    R ∈ spec D ↔ IsLocalSubalgebra R ∧ D ≤ R ∧ ∀ x ∈ R, ∃ a ∈ D, ∃ b ∈ D, IsUnitIn R b ∧ x = a / b := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨isLocalSubalgebra_localizationAt hp, le_localizationAt D p, fun x hx => ?_⟩
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 hx
    exact ⟨a, a.2, b, b.2, isUnitIn_localizationAt hb, e⟩
  · rintro ⟨hL, hle, hfr⟩
    have := isLocalRing_of_isLocalSubalgebra hL
    let p : Ideal D := (IsLocalRing.maximalIdeal R).comap (Subalgebra.inclusion hle)
    have hp : p.IsPrime := Ideal.comap_isPrime _ _
    have hmem : ∀ d : D, d ∉ p ↔ IsUnitIn R (d : K) := by
      intro d
      have e := isUnitIn_coe_iff (Subalgebra.inclusion hle d)
      change IsUnitIn R (d : K) ↔ _ at e
      rw [e]
      show ¬ (Subalgebra.inclusion hle d ∈ IsLocalRing.maximalIdeal R) ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    refine ⟨p, hp, le_antisymm (fun x hx => ?_) ?_⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
      rw [div_eq_mul_inv]
      exact mul_mem (le_localizationAt D p ha) (inv_mem_localizationAt (b := ⟨b, hb⟩) ((hmem ⟨b, hb⟩).2 hbu))
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hle hx) ?_)
      rintro _ ⟨b, hb, rfl⟩
      exact ((hmem b).1 hb).2.2

theorem pow_mul_inv_pow_eq_one {f : K} (hf0 : f ≠ 0) (k : ℕ) : f ^ k * f⁻¹ ^ k = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hf0, one_pow]

theorem exists_eq_mul_inv_pow_of_mem_adjoin {B : Subalgebra Λ K} {f x : K} (hf : f ∈ B) (hf0 : f ≠ 0)
    (hx : x ∈ Algebra.adjoin Λ ((B : Set K) ∪ {f⁻¹})) : ∃ b ∈ B, ∃ n : ℕ, x = b * f⁻¹ ^ n := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hx; exact ⟨1, B.one_mem, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨algebraMap Λ K r, B.algebraMap_mem r, 0, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨b₁, h₁, n, rfl⟩ := a; obtain ⟨b₂, h₂, m, rfl⟩ := b
    refine ⟨b₁ * f ^ m + b₂ * f ^ n, add_mem (mul_mem h₁ (pow_mem hf m)) (mul_mem h₂ (pow_mem hf n)), n + m, ?_⟩
    rw [pow_add]
    linear_combination (-(b₁ * f⁻¹ ^ n)) * pow_mul_inv_pow_eq_one hf0 m - (b₂ * f⁻¹ ^ m) * pow_mul_inv_pow_eq_one hf0 n
  | mul x y _ _ a b =>
    obtain ⟨b₁, h₁, n, rfl⟩ := a; obtain ⟨b₂, h₂, m, rfl⟩ := b
    exact ⟨b₁ * b₂, mul_mem h₁ h₂, n + m, by rw [pow_add]; ring⟩

theorem isUnitIn_pow {R : Subalgebra Λ K} {x : K} (h : IsUnitIn R x) (k : ℕ) : IsUnitIn R (x ^ k) :=
  ⟨pow_mem h.1 k, pow_ne_zero _ h.2.1, by rw [← inv_pow]; exact pow_mem h.2.2 k⟩

theorem spec_adjoin_inv_eq {B : Subalgebra Λ K} {f : K} (hf : f ∈ B) (hf0 : f ≠ 0) :
    spec (Algebra.adjoin Λ ((B : Set K) ∪ {f⁻¹})) = {R | R ∈ spec B ∧ f⁻¹ ∈ R} := by
  have hBD : B ≤ Algebra.adjoin Λ ((B : Set K) ∪ {f⁻¹}) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfD : f⁻¹ ∈ Algebra.adjoin Λ ((B : Set K) ∪ {f⁻¹}) := Algebra.subset_adjoin (Or.inr rfl)
  ext R
  constructor
  · intro h
    obtain ⟨hL, hDR, hfr⟩ := mem_spec_iff_isLocalSubalgebra.1 h
    refine ⟨mem_spec_iff_isLocalSubalgebra.2 ⟨hL, hBD.trans hDR, fun x hx => ?_⟩, hDR hfD⟩
    have hfU : IsUnitIn R f := ⟨hDR (hBD hf), hf0, hDR hfD⟩
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
    obtain ⟨a', ha', n, rfl⟩ := exists_eq_mul_inv_pow_of_mem_adjoin hf hf0 ha
    obtain ⟨b', hb', m, rfl⟩ := exists_eq_mul_inv_pow_of_mem_adjoin hf hf0 hb
    have hu : IsUnitIn R (b' * f ^ n) := by
      have e : b' * f ^ n = (b' * f⁻¹ ^ m) * f ^ (m + n) := by
        rw [pow_add]; linear_combination (-(b' * f ^ n)) * pow_mul_inv_pow_eq_one hf0 m
      rw [e]; exact isUnitIn_mul hbu (isUnitIn_pow hfU _)
    refine ⟨a' * f ^ m, mul_mem ha' (pow_mem hf m), b' * f ^ n, mul_mem hb' (pow_mem hf n), hu, ?_⟩
    rw [div_eq_div_iff hbu.2.1 hu.2.1]
    linear_combination (a' * b') * pow_mul_inv_pow_eq_one hf0 n - (a' * b') * pow_mul_inv_pow_eq_one hf0 m
  · rintro ⟨hRB, hfR⟩
    obtain ⟨hL, hBR, hfr⟩ := mem_spec_iff_isLocalSubalgebra.1 hRB
    refine mem_spec_iff_isLocalSubalgebra.2 ⟨hL, Algebra.adjoin_le (Set.union_subset hBR (Set.singleton_subset_iff.2 hfR)), fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hbu, e⟩ := hfr x hx
    exact ⟨a, hBD ha, b, hBD hb, hbu, e⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
