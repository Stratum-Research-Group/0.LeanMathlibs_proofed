import Foliation.Compat.Algebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.Characters
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

abbrev _root_.Foliation.Compat.Algebra.TorusCharacter.characterUnits := @Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.characterUnits
abbrev _root_.Foliation.Compat.Algebra.TorusCharacter.character := @Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.character
theorem _root_.Foliation.Compat.Algebra.TorusCharacter.character_apply : type_of% @Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.character_apply := @Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.character_apply

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Algebra.TorusCharacter
universe u
variable {k : Type u} [Field k] {j : ℕ}
theorem characterUnits_eq_prod (l : Fin j → ℤ) (t : Fin j → kˣ) : Foliation.Compat.Algebra.TorusCharacter.characterUnits l t = ∏ i, t i ^ l i := rfl
theorem characterUnits_zero (t : Fin j → kˣ) : Foliation.Compat.Algebra.TorusCharacter.characterUnits (0 : Fin j → ℤ) t = 1 := by
  rw [Foliation.Compat.Algebra.TorusCharacter.characterUnits_eq_prod]
  simp
theorem characterUnits_add (l l' : Fin j → ℤ) (t : Fin j → kˣ) : Foliation.Compat.Algebra.TorusCharacter.characterUnits (l + l') t = Foliation.Compat.Algebra.TorusCharacter.characterUnits l t * Foliation.Compat.Algebra.TorusCharacter.characterUnits l' t := by
  simp only [Foliation.Compat.Algebra.TorusCharacter.characterUnits_eq_prod, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
theorem characterUnits_inv (l : Fin j → ℤ) (t : Fin j → kˣ) : Foliation.Compat.Algebra.TorusCharacter.characterUnits l t⁻¹ = (Foliation.Compat.Algebra.TorusCharacter.characterUnits l t)⁻¹ :=
  map_inv (Foliation.Compat.Algebra.TorusCharacter.characterUnits l) t
theorem exists_zpow_ne_one [Infinite k] (n : ℤ) (hn : n ≠ 0) : ∃ u : kˣ, u ^ n ≠ 1 := by
  classical
  have hm : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    (insert (0 : k) (Polynomial.nthRoots n.natAbs (1 : k)).toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or] at hx
  obtain ⟨hx0, hx1⟩ := hx
  rw [Polynomial.mem_nthRoots hm] at hx1
  refine ⟨Units.mk0 x hx0, fun h => hx1 ?_⟩
  have h' : (Units.mk0 x hx0) ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with e | e
    · rw [e, zpow_natCast] at h; exact h
    · rw [e, zpow_neg, zpow_natCast, inv_eq_one] at h; exact h
  have := congrArg Units.val h'
  simpa using this
theorem character_mulSingle (l : Fin j → ℤ) (i : Fin j) (u : kˣ) :
    Foliation.Compat.Algebra.TorusCharacter.character l (Pi.mulSingle i u) = ((u ^ l i : kˣ) : k) := by
  rw [Foliation.Compat.Algebra.TorusCharacter.character_apply, Foliation.Compat.Algebra.TorusCharacter.characterUnits_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.mulSingle_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem character_injective [Infinite k] : Function.Injective (Foliation.Compat.Algebra.TorusCharacter.character : (Fin j → ℤ) → (Fin j → kˣ) →* k) := by
  intro l l' h
  funext i
  by_contra hne
  obtain ⟨u, hu⟩ := Foliation.Compat.Algebra.TorusCharacter.exists_zpow_ne_one (k := k) (l i - l' i) (sub_ne_zero.mpr hne)
  apply hu
  have e := DFunLike.congr_fun h (Pi.mulSingle i u)
  rw [Foliation.Compat.Algebra.TorusCharacter.character_mulSingle, Foliation.Compat.Algebra.TorusCharacter.character_mulSingle] at e
  rw [zpow_sub, Units.val_inj.mp e, mul_inv_cancel]
theorem mem_of_forall_sum_character_smul_mem [Infinite k] {V : Type*} [AddCommGroup V] [Module k V] (W : Submodule k V)
    (s : Finset (Fin j → ℤ)) (y : (Fin j → ℤ) → V) (h : ∀ t : Fin j → kˣ, ∑ l ∈ s, Foliation.Compat.Algebra.TorusCharacter.character l t • y l ∈ W) :
    ∀ l ∈ s, y l ∈ W := by
  have hli : LinearIndependent k (fun l : Fin j → ℤ => ((Foliation.Compat.Algebra.TorusCharacter.character l : (Fin j → kˣ) →* k) : (Fin j → kˣ) → k)) :=
    (linearIndependent_monoidHom (Fin j → kˣ) k).comp _ Foliation.Compat.Algebra.TorusCharacter.character_injective
  intro l hl
  rw [← Submodule.Quotient.mk_eq_zero]
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  have hsum : ∑ m ∈ s, φ (Submodule.Quotient.mk (y m)) • ((Foliation.Compat.Algebra.TorusCharacter.character m : (Fin j → kˣ) →* k) : (Fin j → kˣ) → k) = 0 := by
    funext t
    have h0 : φ (Submodule.Quotient.mk (∑ m ∈ s, Foliation.Compat.Algebra.TorusCharacter.character m t • y m) : V ⧸ W) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero W).mpr (h t), map_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h0]
    simp only [← Submodule.mkQ_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  exact linearIndependent_iff'.mp hli s _ hsum l hl
end Foliation.Compat.Algebra.TorusCharacter

namespace Foliation.Compat.Algebra.TorusCharacter
end Foliation.Compat.Algebra.TorusCharacter
