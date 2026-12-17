import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal

namespace SimpleNormalCrossingsLocalRing

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial IsLocalRing
open scoped BigOperators

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem mem_maximalIdeal_iff_mem_nonUnitsIn {R : Subalgebra k K} [IsLocalRing R] (t : R) : t ∈ maximalIdeal R ↔ (t : K) ∈ nonUnitsIn R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff]
  exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} (f : R) (g : K) :
    g ∈ radicalIn R {(f : K)} ↔ ∃ hg : g ∈ R, (⟨g, hg⟩ : R) ∈ (Ideal.span {f}).radical := by
  constructor
  · rintro ⟨hg, n, hn⟩
    obtain ⟨t, ht⟩ := mem_spanIn_singleton.1 hn
    refine ⟨hg, n, Ideal.mem_span_singleton'.2 ⟨t, Subtype.ext ?_⟩⟩
    rw [SubmonoidClass.coe_pow, Subalgebra.coe_mul]; exact ht.symm
  · rintro ⟨hg, n, hn⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hg, n, mem_spanIn_singleton.2 ⟨t, ?_⟩⟩
    have := congrArg Subtype.val ht
    rw [SubmonoidClass.coe_pow, Subalgebra.coe_mul] at this
    exact this.symm

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} (f : R) {S : Set K} (h : S ⊆ radicalIn R {(f : K)}) :
    spanIn R S ⊆ radicalIn R {(f : K)} := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact (mem_radicalIn_singleton_iff f 0).2 ⟨R.zero_mem, by
      rw [show (⟨0, R.zero_mem⟩ : R) = 0 from rfl]; exact Ideal.zero_mem _⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨hx, h1⟩ := (mem_radicalIn_singleton_iff f x).1 h1
    obtain ⟨hy, h2⟩ := (mem_radicalIn_singleton_iff f y).1 h2
    exact (mem_radicalIn_singleton_iff f _).2 ⟨R.add_mem hx hy, by
      rw [show (⟨x + y, R.add_mem hx hy⟩ : R) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl]; exact Ideal.add_mem _ h1 h2⟩
  | smul a x _ h1 =>
    obtain ⟨hx, h1⟩ := (mem_radicalIn_singleton_iff f x).1 h1
    have hax : a • x = ((a * ⟨x, hx⟩ : R) : K) := by rw [Subalgebra.smul_def]; rfl
    rw [hax]
    exact (mem_radicalIn_singleton_iff f _).2 ⟨(a * ⟨x, hx⟩ : R).2, Ideal.mul_mem_left _ a h1⟩

def IsSimpleNormalCrossingsAtLocalRing (π : IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R] : Prop :=
  IsRegularLocalRing R ∧ ∃ (s : ℕ) (x : Fin s → R), IsPartOfRegularSystemOfParameters x ∧ radicalIn R (π R) = radicalIn R {((∏ l, x l : R) : K)}

end

end SimpleNormalCrossingsLocalRing

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal
