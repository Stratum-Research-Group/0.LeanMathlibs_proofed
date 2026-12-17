import Mathlib
open KaehlerDifferential
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction

theorem ring_structure {O V V' M : Type*} [CommRing O] [CommRing V] [CommRing V'] [IsDomain V'] [Algebra O V] [Algebra O V'] [Algebra V V']
    [IsScalarTower O V V'] [AddCommGroup M] [Module V' M] (dd : V' →+ M) (hL : ∀ x y, dd (x * y) = x • dd y + y • dd x)
    (h0 : ∀ v : V, dd (algebraMap V V' v) = 0) (hTf : Submodule.torsion V' Ω[V'⁄O] = ⊥) (p : ℕ) (π q : O) (hq : (p : O) = π * q)
    (hπ : algebraMap O V' π ≠ 0) (a : V) (β : V') (hβ : β ^ p = algebraMap V V' a) (ω : Ω[V⁄O]) (hω : D O V a = π • ω) :
    (algebraMap O V' q * β ^ (p - 1)) • dd β = 0 := by
  letI : Module O M := Module.compHom M (algebraMap O V')
  haveI : IsScalarTower O V' M := ⟨fun c x m => by
    change (c • x) • m = algebraMap O V' c • (x • m)
    rw [Algebra.smul_def, mul_smul]⟩
  have h0' : ∀ c : O, dd (algebraMap O V' c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply O V V']; exact h0 _
  let δ : Derivation O V' M := Derivation.mk'
    { toFun := dd
      map_add' := map_add dd
      map_smul' := fun c x => by
        change dd (c • x) = algebraMap O V' c • dd x
        rw [Algebra.smul_def, hL, h0', smul_zero, add_zero] } hL
  have hδ : ∀ x, δ x = dd x := fun _ => rfl
  let μ := KaehlerDifferential.map O O V V'
  have hzero : ∀ η : Ω[V⁄O], δ.liftKaehlerDifferential (μ η) = 0 := by
    intro η
    have hη : η ∈ Submodule.span V (Set.range (D O V)) := by rw [span_range_derivation]; trivial
    induction hη using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, hδ, h0]
    | zero => rw [map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | smul r y _ hy => rw [map_smul, ← algebraMap_smul V' r (μ y), map_smul, hy, smul_zero]
  have h1 : μ (D O V a) = (p : V') • (β ^ (p - 1) • D O V' β) := by
    rw [KaehlerDifferential.map_D, ← hβ, Derivation.leibniz_pow, Nat.cast_smul_eq_nsmul]
  have h2 : μ (π • ω) = algebraMap O V' π • μ ω := by
    rw [← algebraMap_smul V π ω, map_smul, ← algebraMap_smul V' (algebraMap O V π) (μ ω), ← IsScalarTower.algebraMap_apply]
  have hp : (p : V') = algebraMap O V' π * algebraMap O V' q := by
    rw [← map_mul, ← hq, map_natCast]
  have h3 : algebraMap O V' π • ((algebraMap O V' q * β ^ (p - 1)) • D O V' β - μ ω) = 0 := by
    rw [smul_sub, ← h2, ← hω, h1, hp, smul_smul, smul_smul, mul_assoc, sub_self]
  have h4 : (algebraMap O V' q * β ^ (p - 1)) • D O V' β - μ ω = 0 := by
    have hm : (algebraMap O V' q * β ^ (p - 1)) • D O V' β - μ ω ∈ Submodule.torsion V' Ω[V'⁄O] :=
      (Submodule.mem_torsion_iff _).2 ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hπ⟩, h3⟩
    rw [hTf] at hm
    exact (Submodule.mem_bot V').1 hm
  have h5 := congrArg δ.liftKaehlerDifferential (sub_eq_zero.1 h4)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hzero, hδ] at h5
  exact h5

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.DerivationReduction
