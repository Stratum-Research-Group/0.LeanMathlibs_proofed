import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCombination
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.PderivCombinationRelativePBasis
open Desingularization.LogResolution.FiberSystems.TranslationComposition

theorem pderivCombinationOf_of_isRelativePBasis {k L P : Type u} [Field k] [Field L] [Algebra k L] [Field P] [Algebra k P] {m n : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p] {ex : L →ₐ[k] MvPowerSeries (Fin m) P} {y : Fin n → L}
    (B : IntermediateField k L) (hR : Desingularization.LogResolution.FiberSystems.IsRelativePBasis B y)
    (hB : ∀ b ∈ B, ∀ j, MvPowerSeries.pderiv (R := P) j (ex b) = 0) (h : L) : PderivCombinationOf ex y h := by
  classical
  obtain ⟨l, tb, hBeq, hpb⟩ := hR
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hq : ringExpChar L = p := ringExpChar.eq L p
  obtain ⟨a, ha, -⟩ := hpb h
  have hzero : PderivCombinationOf ex y (0 : L) := pderivCombinationOf_of_pderiv_eq_zero fun j => by simp
  have hone : PderivCombinationOf ex y (1 : L) := pderivCombinationOf_of_pderiv_eq_zero fun j => by simp
  have hτ : ∀ i, PderivCombinationOf ex y (Sum.elim tb y i) := by
    rintro (i | i)
    · refine pderivCombinationOf_of_pderiv_eq_zero fun j => hB _ ?_ j
      rw [hBeq]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
    · exact pderivCombinationOf_generator i
  have hpow : ∀ {g : L} (e : ℕ), PderivCombinationOf ex y g → PderivCombinationOf ex y (g ^ e) := by
    intro g e hg
    induction e with
    | zero => simpa using hone
    | succ e ih => rw [pow_succ]; exact pderivCombinationOf_mul ih hg
  have hfrob : ∀ g : L, PderivCombinationOf ex y (g ^ ringExpChar L) := by
    intro g
    refine pderivCombinationOf_of_pderiv_eq_zero fun j => ?_
    rw [hq, map_pow, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul P, CharP.cast_eq_zero, zero_smul]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ x ∈ s, PderivCombinationOf ex y (f x)) →
      PderivCombinationOf ex y (∑ x ∈ s, f x) := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact pderivCombinationOf_add (hf x (Finset.mem_insert_self x s)) (ih fun z hz => hf z (Finset.mem_insert_of_mem hz))
  have hprod : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ x ∈ s, PderivCombinationOf ex y (f x)) →
      PderivCombinationOf ex y (∏ x ∈ s, f x) := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      exact pderivCombinationOf_mul (hf x (Finset.mem_insert_self x s)) (ih fun z hz => hf z (Finset.mem_insert_of_mem hz))
  rw [ha]
  exact hsum _ _ fun I _ => pderivCombinationOf_mul (hprod _ _ fun i _ => hpow _ (hτ i)) (hfrob _)

end Desingularization.LogResolution.FiberSystems.PderivCombinationRelativePBasis
