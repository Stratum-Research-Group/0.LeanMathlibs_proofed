import Foliation.AllRanks.Global.Stages.NextSystemAssembly
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitEtale
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.AllRanks.Global.Stages.DominationOfLocalRings
import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Compat.Algebra.TrivialLogBlowup

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

section E

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_locE_self (C : Subalgebra k E) (Q : Ideal C) : C ≤ locE C Q := by
  intro x hx
  show x ∈ localizationAt C Q
  exact Algebra.subset_adjoin (Or.inl hx)

theorem isUnitIn_locE_of_not_mem {C : Subalgebra k E} (Q : Ideal C) (hQ : Q.IsPrime) {a : E} (ha : a ∈ C)
    (haQ : a ∉ idealSet Q) : IsUnitIn (locE C Q) a := by
  have hne : (⟨a, ha⟩ : C) ∉ Q := fun h => haQ ⟨_, h, rfl⟩
  refine ⟨le_locE_self C Q ha, ?_, ?_⟩
  · intro h0
    apply hne
    have : (⟨a, ha⟩ : C) = 0 := Subtype.ext h0
    rw [this]; exact Q.zero_mem
  · show a⁻¹ ∈ localizationAt C Q
    exact Algebra.subset_adjoin (Or.inr ⟨⟨a, ha⟩, hne, rfl⟩)

theorem not_isUnitIn_locE_of_mem {C : Subalgebra k E} (Q : Ideal C) (hQ : Q.IsPrime) {a : E} (ha : a ∈ idealSet Q) :
    ¬ IsUnitIn (locE C Q) a := by
  rintro ⟨-, ha0, hinv⟩
  obtain ⟨x, b, hb, hxb⟩ := exists_eq_div_of_mem_locE C Q hQ hinv
  obtain ⟨a', ha', rfl⟩ := ha
  have hb0 : (b : E) ≠ 0 := fun h => hb (by
    rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero C).symm)]; exact Q.zero_mem)
  have e1 : (x : E) = (a' : E)⁻¹ * b := by rw [hxb, div_mul_cancel₀ _ hb0]
  have e2 : (b : E) = (a' : E) * x := by rw [e1, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have e3 : b = a' * x := Subtype.ext (by rw [e2]; rfl)
  exact hb (e3 ▸ Q.mul_mem_right x ha')

theorem isUnitIn_mul {R : Subalgebra k E} {x y : E} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k E} {x : E} (hx : IsUnitIn R x) (m : ℕ) : IsUnitIn R (x ^ m) :=
  ⟨R.pow_mem hx.1 m, pow_ne_zero m hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 m⟩

theorem inv_mem_of_mul_inv_mem {T : Subalgebra k E} {y z : E} (hz : z ∈ T) (hz0 : z ≠ 0) (h : (y * z)⁻¹ ∈ T) :
    y⁻¹ ∈ T := by
  have : y⁻¹ = z * (y * z)⁻¹ := by
    rw [mul_inv, mul_comm y⁻¹, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  rw [this]; exact T.mul_mem hz h

theorem inv_mem_of_mul_inv_mem' {T : Subalgebra k E} {y z : E} (hz : z ∈ T) (hz0 : z ≠ 0) (h : (z * y)⁻¹ ∈ T) :
    y⁻¹ ∈ T := inv_mem_of_mul_inv_mem hz hz0 (by rw [mul_comm]; exact h)

theorem locE_dominates_locE_comap {O C : Subalgebra k E} (h : O ≤ C) (Q : Ideal C) (hQ : Q.IsPrime) :
    Dominates (locE C Q) (locE O (Q.comap (Subalgebra.inclusion h))) := by
  have hp : (Q.comap (Subalgebra.inclusion h)).IsPrime := Ideal.comap_isPrime _ Q
  have hps := idealSet_comap_inclusion_eq_inter h Q
  have hle : locE O (Q.comap (Subalgebra.inclusion h)) ≤ locE C Q := by
    show localizationAt O _ ≤ _
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact le_locE_self C Q (h hy)
    · have hbQ : (b : E) ∉ idealSet Q := fun hh => hb (by
        have : (b : E) ∈ idealSet (Q.comap (Subalgebra.inclusion h)) := by rw [hps]; exact ⟨hh, b.2⟩
        obtain ⟨b', hb', hbe⟩ := this
        rwa [← Subtype.ext hbe])
      exact (isUnitIn_locE_of_not_mem Q hQ (h b.2) hbQ).2.2
  refine ⟨hle, ?_⟩
  rintro x ⟨hx, hxU⟩
  refine ⟨hle hx, ?_⟩
  intro hU
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE O _ hp hx
  have hb0 : (b : E) ≠ 0 := fun h0 => hb (by
    rw [Subtype.ext (h0.trans (ZeroMemClass.coe_zero O).symm)]; exact Ideal.zero_mem _)
  have hbU : IsUnitIn (locE O (Q.comap (Subalgebra.inclusion h))) (b : E) :=
    isUnitIn_locE_of_not_mem _ hp b.2 (fun hh => hb (by obtain ⟨b', hb', hbe⟩ := hh; rwa [← Subtype.ext hbe]))
  by_cases ha : a ∈ Q.comap (Subalgebra.inclusion h)
  · have haQ : (a : E) ∈ idealSet Q := ⟨_, ha, rfl⟩
    apply not_isUnitIn_locE_of_mem Q hQ haQ
    have : (a : E) = (a : E) / b * b := by rw [div_mul_cancel₀ _ hb0]
    rw [this]
    exact isUnitIn_mul hU ⟨hle hbU.1, hbU.2.1, hle hbU.2.2⟩
  · apply hxU
    have haU := isUnitIn_locE_of_not_mem _ hp a.2 (fun hh => ha (by obtain ⟨a', ha', hae⟩ := hh; rwa [← Subtype.ext hae]))
    refine ⟨hx, div_ne_zero haU.2.1 hb0, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hbU.1 haU.2.2

theorem dominates_trans_field {K' : Type u} [Field K'] [Algebra k K'] {A B C : Subalgebra k K'} (h1 : Dominates A B)
    (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end E

section K

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def restrictK (T : Subalgebra k E) : Subalgebra k K := T.comap K.val

theorem isLocalSubalgebra_restrictK {T : Subalgebra k E} (hT : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (restrictK K T) := by
  intro x hx
  have hU : ∀ y : K, IsUnitIn T (y : E) → IsUnitIn (restrictK K T) y := by
    intro y ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by rw [h0]; rfl), ?_⟩
    show K.val y⁻¹ ∈ T
    rw [map_inv₀]; exact h3
  rcases hT (x : E) hx with h | h
  · exact Or.inl (hU x h)
  · exact Or.inr (hU (1 - x) (by simpa using h))

theorem nonUnits_toE_of_nonUnits {R : Subalgebra k K} {y : K} (hy : y ∈ nonUnits R) : (y : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
  rintro ⟨-, hne, z, hz, hzeq⟩
  apply hy.2
  refine ⟨hy.1, fun h0 => hne (by rw [h0]; rfl), ?_⟩
  have : z = y⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val y).symm
  rw [← this]; exact hz

theorem dominates_restrictK {T : Subalgebra k E} {R : Subalgebra k K} (h : Dominates T (Statement.mapToExtension K R)) :
    Dominates (restrictK K T) R := by
  refine ⟨fun y hy => h.1 ⟨y, hy, rfl⟩, ?_⟩
  intro y hy
  have h1 := h.2 (nonUnits_toE_of_nonUnits K hy)
  refine ⟨h1.1, ?_⟩
  rintro ⟨-, hne, hinv⟩
  apply h1.2
  refine ⟨h1.1, fun h0 => hne (Subtype.ext h0), ?_⟩
  have : ((y⁻¹ : K) : E) = (y : E)⁻¹ := map_inv₀ K.val y
  rw [← this]; exact hinv

end K

end Foliation.AllRanks.Global.Stages

end
