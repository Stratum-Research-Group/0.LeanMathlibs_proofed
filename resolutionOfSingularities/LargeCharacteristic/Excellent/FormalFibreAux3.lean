import LargeCharacteristic.Excellent.FormalFibreAux2
import LargeCharacteristic.Excellent.DualDerivations

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

section Fibre

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [CharP O p]

attribute [local instance] excFormalFibreAux_expChar

abbrev excFormalFibreAux_fib (P : Ideal O) (y : Ideal (AdicCompletion (maximalIdeal O) O))
    [y.IsPrime] : Type u :=
  Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))

theorem excFormalFibreAux_fib_facts (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    Nontrivial (excFormalFibreAux_fib P y) ∧ IsLocalRing (excFormalFibreAux_fib P y) ∧
      CharP (excFormalFibreAux_fib P y) p ∧ IsNoetherianRing (excFormalFibreAux_fib P y) := by
  have haP : P.map (algebraMap O (Localization.AtPrime y)) ≤ maximalIdeal (Localization.AtPrime y) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O)
      (Localization.AtPrime y), IsLocalization.AtPrime.to_map_mem_maximal_iff _ y, ← Ideal.mem_comap, hy]
    exact hx
  have h1 : Nontrivial (excFormalFibreAux_fib P y) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top haP)
  have h2 : IsLocalRing (excFormalFibreAux_fib P y) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have h3 : CharP (excFormalFibreAux_fib P y) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap O _),
      CharP.cast_eq_zero, map_zero]
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completion_isNoetherianRing O p
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  exact ⟨h1, h2, h3, inferInstance⟩

end Fibre

section FibreDer

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [CharP O p]

attribute [local instance] excFormalFibreAux_expChar

abbrev excFormalFibreAux_GAt (O : Type u) [CommRing O] [IsLocalRing O] (P : Ideal O) [P.IsPrime] : Prop :=
  ∀ (L : Type u) [CommRing L] (_ : IsField L) [Algebra O L] [Algebra P.ResidueField L]
    [IsScalarTower O P.ResidueField L] [Module.Finite P.ResidueField L],
    IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) L)

theorem excFormalFibreAux_fib_regular (p : ℕ) [Fact p.Prime] [CharP O p] (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P)
    (hG : excFormalFibreAux_GAt O P) : IsRegularLocalRing (excFormalFibreAux_fib P y) := by
  have h := excFormalFibreAux_core P y hy hG (Fin.elim0 : Fin 0 → P.ResidueField)
    (isPIndependent_of_isEmpty (Fact.out : p.Prime).ne_zero _)
  exact IsRegularLocalRing.of_ringEquiv (excFormalFibreAux_equivZero (p := p)
    (fun i => excFormalFibreAux_rho P y hy ((Fin.elim0 : Fin 0 → P.ResidueField) i)))

theorem excFormalFibreAux_addHom {A : Type*} [CommRing A] (d : Derivation ℤ A A) :
    ∃ δ : A →+ A, (∀ x, δ x = d x) ∧ ∀ a c, δ (a * c) = a * δ c + c * δ a := by
  refine ⟨d.toLinearMap.toAddMonoidHom, fun x => rfl, fun a c => ?_⟩
  have h := d.leibniz a c
  simp only [smul_eq_mul] at h
  exact h

set_option maxHeartbeats 1600000 in
open scoped Classical in

theorem excFormalFibreAux_derivations (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P)
    (hG : excFormalFibreAux_GAt O P) (B : Set P.ResidueField)
    (hB : IsPIndependent p (Subtype.val : B → P.ResidueField)) :
    letI := (excFormalFibreAux_fib_facts (p := p) P y hy).2.1
    ∃ δ : B → (AdicCompletion (maximalIdeal (excFormalFibreAux_fib P y)) (excFormalFibreAux_fib P y) →+
        AdicCompletion (maximalIdeal (excFormalFibreAux_fib P y)) (excFormalFibreAux_fib P y)),
      (∀ i a c, δ i (a * c) = a * δ i c + c * δ i a) ∧
      ∀ i j : B, δ i (algebraMap _ _ (excFormalFibreAux_rho P y hy j)) = if j = i then 1 else 0 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := excFormalFibreAux_fib_facts (p := p) P y hy
  set S := excFormalFibreAux_fib P y with hS
  set Sh := AdicCompletion (maximalIdeal S) S with hSh
  have hSreg : IsRegularLocalRing S := excFormalFibreAux_fib_regular p P y hy hG
  have : IsRegularLocalRing Sh := (completion_isRegularLocalRing_iff S p).mpr hSreg
  have : CharP Sh p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap S Sh),
      CharP.cast_eq_zero, map_zero]
  have key := dualDerivations_complete (p := p) (S := Sh)
    (fun j : B => algebraMap S Sh (excFormalFibreAux_rho P y hy j))
  obtain ⟨d, hd⟩ := key (fun T => by
    let e := T.equivFin
    let bb : Fin T.card → P.ResidueField := fun k => ((e.symm k : T) : B)
    have hinj : Function.Injective (fun k : Fin T.card => ((e.symm k : T) : B)) :=
      fun k k' h => e.symm.injective (Subtype.ext h)
    have hbb : IsPIndependent p bb :=
      PBasis.isPIndependent_comp_injective (Fact.out : p.Prime).pos hB hinj
    have hr1 := excFormalFibreAux_core P y hy hG bb hbb
    have hr2 := excFormalFibreAux_completion (fun k => excFormalFibreAux_rho P y hy (bb k)) hr1
    obtain ⟨D', hD'⟩ := dualDerivations_residue (p := p) (S := Sh)
      (fun k => algebraMap S Sh (excFormalFibreAux_rho P y hy (bb k)))
    refine ⟨fun i => D' (e i), fun i j => ?_⟩
    have hj : algebraMap S Sh (excFormalFibreAux_rho P y hy ((j : B) : P.ResidueField)) =
        algebraMap S Sh (excFormalFibreAux_rho P y hy (bb (e j))) := by
      simp [bb]
    rw [hj]
    dsimp only
    convert hD' (e i) (e j) using 1
    simp [e.injective.eq_iff])
  choose δ hδ hδl using fun i => excFormalFibreAux_addHom (d i)
  exact ⟨δ, hδl, fun i j => by rw [hδ, hd]⟩

end FibreDer

end Excellent

end LargeCharacteristic

end
