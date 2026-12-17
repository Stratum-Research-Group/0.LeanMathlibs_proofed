import LargeCharacteristic.LocalInvariant.Defs

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

theorem isLocalCompletion_adicCompletion (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    IsLocalCompletion (algebraMap A (AdicCompletion (maximalIdeal A) A)) := by
  have hfg : (maximalIdeal A).FG := IsNoetherian.noetherian _
  have hmax : maximalIdeal (AdicCompletion (maximalIdeal A) A) =
      (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) :=
    AdicCompletion.maximalIdeal_eq_map
  have hker : ∀ (k : ℕ) (b : AdicCompletion (maximalIdeal A) A),
      b ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ k ↔
        AdicCompletion.eval (maximalIdeal A) A k b = 0 := by
    intro k b
    rw [hmax, ← Ideal.map_pow, ← LinearMap.mem_ker,
      ← AdicCompletion.pow_smul_top_eq_ker_eval hfg, Ideal.smul_top_eq_map,
      Submodule.restrictScalars_mem]
  have hof : ∀ a : A, algebraMap A (AdicCompletion (maximalIdeal A) A) a =
      AdicCompletion.of (maximalIdeal A) A a := fun a => by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hmem : ∀ (k : ℕ) (a : A), a ∈ (maximalIdeal A ^ k • ⊤ : Submodule A A) ↔
      a ∈ maximalIdeal A ^ k := fun k a => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · rw [hmax]
    exact AdicCompletion.isAdicComplete_self _ hfg
  · ext a
    rw [Ideal.mem_comap, hker, hof, AdicCompletion.eval_of, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hmem]
  · intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (maximalIdeal A) A k b)
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, hker, map_sub, hof, AdicCompletion.eval_of, ha,
      sub_self]

end LocalInvariant

end LargeCharacteristic

end
