import Foliation.AllRanks.Local.IndEtale.StandardFacts

universe u v w

namespace Foliation.AllRanks.Local.IndEtale

open IsLocalRing

theorem submoduleAdicClosed : SubmoduleAdicClosed.{u, v} := by
  intro R _ _ _ M _ _ _ N
  apply le_antisymm
  · intro x hx
    have hq : N.mkQ x ∈ (⨅ i : ℕ, (maximalIdeal R) ^ i • ⊤ : Submodule R (M ⧸ N)) := by
      rw [Submodule.mem_iInf]; intro i
      have h1 := (Submodule.mem_iInf _).1 hx i
      have h2 : (N ⊔ (maximalIdeal R) ^ i • (⊤ : Submodule R M)).map N.mkQ =
          (maximalIdeal R) ^ i • (⊤ : Submodule R (M ⧸ N)) := by
        rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
          Submodule.mkQ_map_self, bot_sup_eq]
      rw [← h2]; exact Submodule.mem_map_of_mem h1
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top,
      Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  · exact le_iInf fun _ => le_sup_left

theorem freeOfTorsionFreeOverValuationRing : FreeOfTorsionFreeOverValuationRing.{u, v} := by
  intro O _ _ _ M _ _ _ h
  have : Module.Flat O M := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 h
  exact Module.free_of_flat_of_isLocalRing

theorem nakayamaResidueBasis : NakayamaResidueBasis.{u, v} := by
  intro R _ _ P _ _ _ ι e
  refine ⟨fun h => ?_, fun hfree hli => ?_⟩
  · apply le_antisymm le_top
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
      (maximalIdeal_le_jacobson _) (by rw [h])
  · exact Module.IsLocalRing.linearIndependent_of_flat e hli

end Foliation.AllRanks.Local.IndEtale
