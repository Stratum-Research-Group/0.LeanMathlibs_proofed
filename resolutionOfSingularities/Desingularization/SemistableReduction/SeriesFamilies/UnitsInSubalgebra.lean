import Desingularization.SemistableReduction.SeriesFamilies.SpanInRadical
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_mul_eq_one {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : x * y = 1) : Desingularization.LogRegularModels.IsUnitIn R x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y := inv_eq_of_mul_eq_one_right h
  rw [this]; exact hy

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem mem_residueImage_iff {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {z : K'} :
    z ∈ residueImage ρ R ↔ ∃ f : ξ, (f : K) ∈ R ∧ ρ f = z := by
  unfold residueImage; rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem apply_mem_residueImage {ξ R : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : ξ) (hf : (f : K) ∈ R) : ρ f ∈ residueImage ρ R :=
  mem_residueImage_iff.mpr ⟨f, hf, rfl⟩

theorem apply_ne_zero_of_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) : ρ f ≠ 0 :=
  fun h0 => ((hρ.2 f).mp h0) h

theorem apply_eq_zero_of_not_isUnitIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : ¬ Desingularization.LogRegularModels.IsUnitIn ξ (f : K)) : ρ f = 0 :=
  (hρ.2 f).mpr h

theorem isUnitIn_residueImage {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hR : R ≤ ξ) (f : ξ)
    (hf : Desingularization.LogRegularModels.IsUnitIn R (f : K)) : Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) (ρ f) := by
  have hi : (f : K)⁻¹ ∈ ξ := hR hf.2.2
  have h1 : ρ f * ρ ⟨_, hi⟩ = 1 := by
    rw [← map_mul]
    have : f * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hf.2.1])
    rw [this, map_one]
  exact isUnitIn_of_mul_eq_one (apply_mem_residueImage ρ f hf.1) (apply_mem_residueImage ρ _ hf.2.2) h1

theorem mem_nonUnits_residueImage {ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hR : R ≤ ξ) (hL : IsLocalSubalgebra R) (f : ξ)
    (hf : (f : K) ∈ Desingularization.LogRegularModels.nonUnits R) : ρ f ∈ Desingularization.LogRegularModels.nonUnits (residueImage ρ R) := by
  refine ⟨apply_mem_residueImage ρ f hf.1, fun hu => ?_⟩
  obtain ⟨s, hs, hse⟩ := mem_residueImage_iff.mp hu.2.2
  have hfs : ρ (f * s) = 1 := by rw [map_mul, hse, mul_inv_cancel₀ hu.2.1]
  have hfsR : ((f * s : ξ) : K) ∈ R := R.mul_mem hf.1 hs
  rcases hL _ hfsR with h | h
  · apply hf.2
    have : (f : K) * ((s : K) * ((f * s : ξ) : K)⁻¹) = 1 := by
      have h0 := h.2.1
      simp only [Subalgebra.coe_mul] at h0 ⊢
      rw [← mul_assoc]; exact mul_inv_cancel₀ h0
    exact isUnitIn_of_mul_eq_one hf.1 (R.mul_mem hs h.2.2) this
  · have hu' : Desingularization.LogRegularModels.IsUnitIn ξ ((1 - f * s : ξ) : K) := by
      have := isUnitIn_mono hR h; simpa using this
    apply apply_ne_zero_of_isUnitIn hρ hu'
    rw [map_sub, map_one, hfs, sub_self]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def fractionsAwayFromPrime (R : Subalgebra k K) (P : Ideal R) [P.IsPrime] : Subalgebra k K where
  carrier := {z | ∃ a b : R, b ∉ P ∧ z = (a : K) / (b : K)}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    exact ⟨a * a', b * b', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hb hb', by push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
    have hb0' : (b' : K) ≠ 0 := fun h => hb' (by rw [show b' = 0 from Subtype.ext h]; exact P.zero_mem)
    exact ⟨a * b' + a' * b, b * b', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hb hb', by
      push_cast; field_simp⟩
  algebraMap_mem' := by
    intro c
    exact ⟨algebraMap k R c, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

theorem localizationAtPrime_le_fractionsAwayFromPrime (R : Subalgebra k K) (P : Ideal R) [P.IsPrime] : Desingularization.LogRegularModels.localizationAt R P ≤ fractionsAwayFromPrime R P := by
  unfold Desingularization.LogRegularModels.localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact ⟨⟨z, hz⟩, 1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  · exact ⟨1, b, hb, by simp⟩

theorem isUnitIn_localizationAtPrime_iff (R : Subalgebra k K) (P : Ideal R) [P.IsPrime] (x : R) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt R P) (x : K) ↔ x ∉ P := by
  have hR : ∀ y : R, (y : K) ∈ Desingularization.LogRegularModels.localizationAt R P := fun y => Algebra.subset_adjoin (Or.inl y.2)
  constructor
  · rintro ⟨_, hx0, hinv⟩ hxP
    obtain ⟨a, b, hb, he⟩ := localizationAtPrime_le_fractionsAwayFromPrime R P hinv
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
    apply hb
    have : b = a * x := by
      apply Subtype.ext; push_cast
      field_simp at he; rw [he]; ring
    rw [this]; exact P.mul_mem_left a hxP
  · intro hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (by rw [show x = 0 from Subtype.ext h]; exact P.zero_mem)
    exact ⟨hR x, hx0, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩
end

end Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
