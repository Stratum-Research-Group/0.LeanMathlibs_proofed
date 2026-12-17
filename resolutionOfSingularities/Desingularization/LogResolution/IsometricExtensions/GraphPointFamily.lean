import Desingularization.LogResolution.IsometricExtensions.DistanceLimit

namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

lemma exists_injective_fin_of_le_encard {X : Type*} (s : Set X) (N : ℕ) (h : (N : ℕ∞) ≤ s.encard) :
    ∃ g : Fin N → X, Function.Injective g ∧ ∀ i, g i ∈ s := by
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h
  have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hn : Nat.card t = N := by
    rw [Nat.card_coe_set_eq]
    have := hfin.cast_ncard_eq
    rw [htc] at this
    exact_mod_cast this
  have := hfin.to_subtype
  let eqv := (Finite.equivFin t).trans (finCongr hn)
  exact ⟨fun i => (eqv.symm i).1, Subtype.val_injective.comp eqv.symm.injective,
    fun i => hts (eqv.symm i).2⟩

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints
