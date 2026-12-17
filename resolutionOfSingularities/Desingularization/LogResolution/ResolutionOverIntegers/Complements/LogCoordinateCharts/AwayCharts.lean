import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BoundaryChartCovering
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AwayLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem inv_eq_pow_mul_inv_pow_mul {f b : K} (h0 : f ≠ 0) (n : ℕ) : b⁻¹ = f ^ n * (f ^ n * b)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem mem_spec_and_isUnitIn_of_mem_spec_away {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ spec (away A f)) : R ∈ spec A ∧ IsUnitIn R f := by
  obtain ⟨P, hP, rfl⟩ := hR
  let ι := Subalgebra.inclusion (le_away A f)
  let fa : away A f := ⟨f, le_away A f hf⟩
  have hfa : fa ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : fa * ⟨f⁻¹, inv_mem_away A f⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [← this]; exact P.mul_mem_right _ h
  have hp : (P.comap ι).IsPrime := Ideal.comap_isPrime ι P
  have hfp : (⟨f, hf⟩ : A) ∉ P.comap ι := fun h => hfa (Ideal.mem_comap.1 h)
  refine ⟨⟨P.comap ι, hp, le_antisymm ?_ ?_⟩, isUnitIn_localizationAt_of_not_mem hfa⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact away_le_of_inv_mem (le_localizationAt A _) (isUnitIn_localizationAt_of_not_mem hfp).2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := (mem_away_iff hf h0).1 b.2
      have ha : (⟨_, hn⟩ : A) ∉ P.comap ι := by
        intro h
        rw [Ideal.mem_comap] at h
        have e : ι ⟨_, hn⟩ = fa ^ n * b := Subtype.ext (by simp [ι, fa])
        rw [e] at h
        rcases hP.mem_or_mem h with h | h
        · exact hfa (hP.mem_of_pow_mem _ h)
        · exact hb h
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 n]
      exact mul_mem (le_localizationAt A _ (pow_mem hf n)) (isUnitIn_localizationAt_of_not_mem ha).2.2
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_away A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨ι b, fun h => hb (Ideal.mem_comap.2 h), rfl⟩)

theorem mem_spec_away_of_isUnitIn {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ spec A) (hu : IsUnitIn R f) : R ∈ spec (away A f) := by
  obtain ⟨p, hp, rfl⟩ := hR
  let fA : A := ⟨f, hf⟩
  have hfp : fA ∉ p := fun h => not_isUnitIn_localizationAt_of_mem hp h hu
  have hfn : ∀ n : ℕ, fA ^ n ∉ p := fun n h => hfp (hp.mem_of_pow_mem _ h)
  let P : Ideal (away A f) :=
    { carrier := {y | ∃ n : ℕ, ∃ a ∈ p, f ^ n * (y : K) = (a : K)}
      add_mem' := by
        rintro y z ⟨n, a, ha, e⟩ ⟨m, b, hb, e'⟩
        refine ⟨n + m, fA ^ m * a + fA ^ n * b, add_mem (p.mul_mem_left _ ha) (p.mul_mem_left _ hb), ?_⟩
        show f ^ (n + m) * ((y : K) + z) = f ^ m * (a : K) + f ^ n * (b : K)
        rw [← e, ← e']; ring
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      smul_mem' := by
        rintro c y ⟨n, a, ha, e⟩
        obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 c.2
        refine ⟨l + n, ⟨_, hl⟩ * a, p.mul_mem_left _ ha, ?_⟩
        show f ^ (l + n) * ((c : K) * y) = (f ^ l * c) * (a : K)
        rw [← e]; ring }
  have key : ∀ (y : away A f) (l : ℕ) (hl : f ^ l * (y : K) ∈ A), y ∈ P → (⟨_, hl⟩ : A) ∈ p := by
    rintro y l hl ⟨n, a, ha, e⟩
    have : fA ^ n * ⟨_, hl⟩ = fA ^ l * a := Subtype.ext (by
      show f ^ n * (f ^ l * (y : K)) = f ^ l * (a : K)
      rw [← e]; ring)
    have h2 : fA ^ n * ⟨_, hl⟩ ∈ p := by rw [this]; exact p.mul_mem_left _ ha
    exact (hp.mem_or_mem h2).resolve_left (hfn n)
  have hP : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have := key 1 0 (by simp [one_mem]) h
      apply hfn 0; convert this using 1; exact Subtype.ext (by simp)
    · intro y z hyz
      obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 y.2
      obtain ⟨m, hm⟩ := (mem_away_iff hf h0).1 z.2
      have hmem : f ^ (l + m) * ((y * z : away A f) : K) ∈ A := by
        have : f ^ (l + m) * ((y : K) * z) = (f ^ l * y) * (f ^ m * z) := by ring
        show f ^ (l + m) * ((y : K) * z) ∈ A
        rw [this]; exact mul_mem hl hm
      have hyz' := key (y * z) (l + m) hmem hyz
      have e : (⟨_, hmem⟩ : A) = ⟨_, hl⟩ * ⟨_, hm⟩ := Subtype.ext (by
        show f ^ (l + m) * ((y : K) * z) = (f ^ l * y) * (f ^ m * z); ring)
      rw [e] at hyz'
      rcases hp.mem_or_mem hyz' with h | h
      · exact Or.inl ⟨l, _, h, rfl⟩
      · exact Or.inr ⟨m, _, h, rfl⟩
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_away A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨⟨b, le_away A f b.2⟩, ?_, rfl⟩)
      rintro ⟨n, a, ha, e⟩
      have : fA ^ n * b = a := Subtype.ext (by simpa [fA] using e)
      rw [← this] at ha
      exact (hp.mem_or_mem ha).elim (hfn n) hb
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact away_le_of_inv_mem (le_localizationAt A _) hu.2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 b.2
      have ha : (⟨_, hl⟩ : A) ∉ p := fun h => hb ⟨l, _, h, rfl⟩
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 l]
      exact mul_mem (le_localizationAt A _ (pow_mem hf l)) (isUnitIn_localizationAt_of_not_mem ha).2.2

theorem isNormalAffineChart_away_and_spec_away_eq {A : Subalgebra k K} {f : K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hf : f ∈ A) (h0 : f ≠ 0) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away A f) ∧ spec (away A f) = {R ∈ spec A | IsUnitIn R f} := by
  classical
  obtain ⟨⟨t, ht⟩, hfr, hn⟩ := hA
  refine ⟨⟨⟨insert f⁻¹ t, ?_⟩, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rw [Finset.coe_insert]
      refine Algebra.adjoin_le (Set.insert_subset (inv_mem_away A f) fun x hx => le_away A f ?_)
      rw [← ht]; exact Algebra.subset_adjoin hx
    · apply away_le_of_inv_mem
      · rw [← ht]; exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      · exact Algebra.subset_adjoin (by simp)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    exact ⟨a, le_away A f ha, b, le_away A f hb, hb0, e⟩
  · intro x hx
    obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul_of_isIntegral_away hf h0 hx
    exact (mem_away_iff hf h0).2 ⟨N, hn _ hN⟩
  · ext R
    exact ⟨mem_spec_and_isUnitIn_of_mem_spec_away hf h0, fun h => mem_spec_away_of_isUnitIn hf h0 h.1 h.2⟩

theorem away_isLocalization {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    letI := (Subalgebra.inclusion (le_away A f)).toRingHom.toAlgebra
    IsLocalization.Away (⟨f, hf⟩ : A) (away A f) := by
  letI := (Subalgebra.inclusion (le_away A f)).toRingHom.toAlgebra
  have hinv : f⁻¹ ∈ away A f := inv_mem_away A f
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹ ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
    show f ^ n * f⁻¹ ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := (mem_away_iff hf h0).1 hz
    refine ⟨(⟨f ^ n * z, hn⟩, ⟨⟨f, hf⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show z * f ^ n = f ^ n * z
    ring
  · intro a b h
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    have : a = b := Subtype.ext h'
    rw [this]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
