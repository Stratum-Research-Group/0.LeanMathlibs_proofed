import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open Polynomial

theorem derivation_eq_zero_of_isAlgebraic {A K M : Type*} [CommRing A] [Field K] [CharZero K] [Algebra A K]
    [AddCommGroup M] [Module A M] [Module K M] (δ : Derivation A K M)
    (hinj : Function.Injective (algebraMap A K)) {h : K} (hh : IsAlgebraic A h) : δ h = 0 := by
  have : CharZero A := ⟨fun a b hab => by
    have := congrArg (algebraMap A K) hab
    simpa using this⟩
  have : IsDomain A := hinj.isDomain (algebraMap A K)
  obtain ⟨q, hq0, hq⟩ := hh
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    have h1 := δ.map_aeval q h
    rw [hq, map_zero] at h1
    rcases smul_eq_zero.1 h1.symm with h2 | h2
    · by_cases hd : derivative q = 0
      · exfalso
        have h3 : q.natDegree = 0 := derivative_eq_zero.1 hd
        rw [eq_C_of_natDegree_eq_zero h3, aeval_C] at hq
        apply hq0
        rw [eq_C_of_natDegree_eq_zero h3, hinj (hq.trans (map_zero _).symm), C_0]
      · have h3 : q.natDegree ≠ 0 := fun h3 => hd (by
          rw [eq_C_of_natDegree_eq_zero h3, derivative_C])
        exact ih _ (hn ▸ natDegree_derivative_lt h3) _ hd h2 rfl
    · exact h2

theorem derivation_eq_zero {R K M : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] {ι : Type*} (t : ι → K)
    (halg : ∀ h : K, IsAlgebraic (Algebra.adjoin R (Set.range t)) h) (δ : Derivation R K M)
    (h0 : ∀ i, δ (t i) = 0) (h : K) : δ h = 0 := by
  have hA : ∀ a ∈ Algebra.adjoin R (Set.range t), δ a = 0 := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h0 i
    | algebraMap r => exact δ.map_algebraMap r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  let δA : Derivation (Algebra.adjoin R (Set.range t)) K M :=
    { toFun := δ
      map_add' := map_add δ
      map_smul' := fun a x => by
        have h1 : δ (algebraMap (Algebra.adjoin R (Set.range t)) K a) = 0 := hA _ a.2
        rw [Algebra.smul_def, δ.leibniz, h1, smul_zero, add_zero]; rfl
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
  exact derivation_eq_zero_of_isAlgebraic δA Subtype.val_injective (halg h)

def derivationToField {O C L M : Type*} [CommRing O] [Field C] [Field L] [Algebra O C] [Algebra C L]
    [Algebra O L] [IsScalarTower O C L] [AddCommGroup M] [Module O M] [Module C M] [Module L M]
    [IsScalarTower C L M] (hfr : ∀ c : C, ∃ a b : O, algebraMap O C b ≠ 0 ∧
      algebraMap O C b * c = algebraMap O C a) (δ : Derivation O L M) : Derivation C L M :=
  have hc : ∀ c : C, δ (algebraMap C L c) = 0 := fun c => by
    obtain ⟨a, b, hb, hab⟩ := hfr c
    have h1 : algebraMap O L b * algebraMap C L c = algebraMap O L a := by
      rw [IsScalarTower.algebraMap_apply O C L, IsScalarTower.algebraMap_apply O C L, ← map_mul, hab]
    have h2 := congrArg δ h1
    rw [δ.leibniz, δ.map_algebraMap, δ.map_algebraMap, smul_zero, add_zero] at h2
    refine (smul_eq_zero.1 h2).resolve_left ?_
    rw [IsScalarTower.algebraMap_apply O C L]
    exact fun h => hb ((algebraMap C L).injective (h.trans (map_zero _).symm))
  { toFun := δ
    map_add' := map_add δ
    map_smul' := fun c x => by
      rw [Algebra.smul_def, δ.leibniz, hc, smul_zero, add_zero, algebraMap_smul]; rfl
    map_one_eq_zero' := δ.map_one_eq_zero
    leibniz' := δ.leibniz }

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
