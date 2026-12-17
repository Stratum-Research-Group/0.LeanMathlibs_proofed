import Mathlib

namespace Foliation.AllRanks.Local.Slicing

section Clr

variable {k B F : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra k F] [IsScalarTower k B F]

noncomputable abbrev derivationToFractionField (D : Derivation k B B) : Derivation k B F := (Algebra.linearMap B F).compDer D

theorem derivationToFractionField_apply (D : Derivation k B B) (x : B) : derivationToFractionField (F := F) D x = algebraMap B F (D x) := rfl

theorem derivationToFractionField_injective : Function.Injective (derivationToFractionField (k := k) (B := B) (F := F)) := by
  intro D1 D2 h
  refine Derivation.ext fun x => IsFractionRing.injective B F ?_
  rw [← derivationToFractionField_apply, ← derivationToFractionField_apply, h]

theorem derivationToFractionField_add (D1 D2 : Derivation k B B) : derivationToFractionField (F := F) (D1 + D2) = derivationToFractionField D1 + derivationToFractionField D2 := by
  ext x; simp

theorem derivationToFractionField_smul (b : B) (D : Derivation k B B) : derivationToFractionField (F := F) (b • D) = algebraMap B F b • derivationToFractionField D := by
  ext x; simp [Algebra.smul_def]

theorem derivationToFractionField_sum {ι : Type*} (s : Finset ι) (D : ι → Derivation k B B) :
    derivationToFractionField (F := F) (∑ i ∈ s, D i) = ∑ i ∈ s, derivationToFractionField (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, derivationToFractionField_add, ih]

theorem exists_smul_mem_span_of_mem_fractionField_span (G : Set (Derivation k B B)) (D : Derivation k B B)
    (hD : derivationToFractionField (F := F) D ∈ Submodule.span F (derivationToFractionField '' G)) :
    ∃ h : B, h ≠ 0 ∧ h • D ∈ Submodule.span B G := by
  classical
  obtain ⟨c, hc, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 hD
  obtain ⟨h, hh⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B) (c.support.image c)
  choose b hb using fun g (hg : g ∈ c.support) => hh (c g) (Finset.mem_image_of_mem c hg)
  refine ⟨h, nonZeroDivisors.ne_zero h.2, ?_⟩
  have e : derivationToFractionField (F := F) ((h : B) • D) = derivationToFractionField (∑ g ∈ c.support.attach, b g.1 g.2 • g.1) := by
    rw [derivationToFractionField_smul, ← hsum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, derivationToFractionField_sum]
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [derivationToFractionField_smul, hb g.1 g.2, smul_smul, Algebra.smul_def]
  rw [derivationToFractionField_injective e]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span (hc g.2))

end Clr

section Log

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

theorem logarithmic_of_unit_mul (T : Derivation k B B) {z z' u : B} (hu : IsUnit u) (hz' : z' = u * z)
    (h : T z ∈ Ideal.span {z}) : T z' ∈ Ideal.span {z'} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨v, rfl⟩ := hu
  refine Ideal.mem_span_singleton'.2 ⟨(↑v⁻¹ : B) * (c * v + T v), ?_⟩
  rw [hz', Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hc]
  have : (↑v⁻¹ : B) * v = 1 := by simp
  linear_combination (z * (c * v + T v)) * this

end Log

end Foliation.AllRanks.Local.Slicing
