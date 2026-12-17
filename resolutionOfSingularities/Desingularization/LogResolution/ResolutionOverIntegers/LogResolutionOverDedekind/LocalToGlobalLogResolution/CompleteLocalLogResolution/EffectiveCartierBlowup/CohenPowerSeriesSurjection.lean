import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.PowerSeriesLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.RegularPowerSeriesRings
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace CohenStructure

theorem isAdicComplete_quotient_map {T : Type u} [CommRing T] [IsNoetherianRing T] (I : Ideal T)
    (hI : IsAdicComplete I T) (K : Ideal T) : IsAdicComplete (I.map (Ideal.Quotient.mk K)) (T ⧸ K) := by
  have e : Ideal.Quotient.mk K = algebraMap T (T ⧸ K) := rfl
  rw [e, IsAdicComplete.map_algebraMap_iff]
  have hH : IsHausdorff I (T ⧸ K) := IsHausdorff.of_le_jacobson I (T ⧸ K) hI.le_jacobson
  have hP : IsPrecomplete I (T ⧸ K) := by
    rw [← AdicCompletion.of_surjective_iff]
    intro y
    obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective I (Submodule.mkQ_surjective K) y
    obtain ⟨s, rfl⟩ := (AdicCompletion.of_surjective_iff (I := I) (M := T)).2 hI.toIsPrecomplete z
    exact ⟨K.mkQ s, (AdicCompletion.map_of _ _ _).symm⟩
  exact { hH, hP with }

theorem isFrobeniusFinite_of_ringEquiv {K L : Type u} [Field K] [Field L] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (e : K ≃+* L) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p K) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p L := by
  have heq : frobenius L p = (e : K →+* L).comp ((frobenius K p).comp (e.symm : L →+* K)) := by
    ext x; simp [frobenius_def, map_pow]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite
  rw [heq]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

end CohenStructure

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CohenStructure in
theorem existsSurjPowerSeriesModP : ExistsSurjPowerSeriesModP.{u} := by
  intro p _ A _ _ _ hA _ hff
  obtain ⟨K, hKdef⟩ : ∃ K : Ideal A, K = Ideal.span {(p : A)} := ⟨_, rfl⟩
  subst hKdef
  have hpm : (p : A) ∈ maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hKle : Ideal.span {(p : A)} ≤ maximalIdeal A := by
    rw [Ideal.span_singleton_le_iff_mem]; exact hpm
  have hKt : Ideal.span {(p : A)} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hKle
  have : Nontrivial (A ⧸ Ideal.span {(p : A)}) := Ideal.Quotient.nontrivial_iff.2 hKt
  have hmk : Function.Surjective (Ideal.Quotient.mk (Ideal.span {(p : A)})) := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ Ideal.span {(p : A)}) := IsLocalRing.of_surjective' _ hmk
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {(p : A)})) := IsLocalHom.of_surjective _ hmk
  have hmap := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {(p : A)})) hmk
  have hA' : IsAdicComplete (maximalIdeal (A ⧸ Ideal.span {(p : A)})) (A ⧸ Ideal.span {(p : A)}) := by
    rw [← hmap]
    exact isAdicComplete_quotient_map _ hA _
  let e : ResidueField A →+* ResidueField (A ⧸ Ideal.span {(p : A)}) :=
    ResidueField.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  have he1 : Function.Injective e := e.injective
  have he2 : Function.Surjective e := by
    intro y
    obtain ⟨a', rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, rfl⟩ := hmk a'
    exact ⟨IsLocalRing.residue A a, ResidueField.map_residue _ a⟩
  have : CharP (ResidueField (A ⧸ Ideal.span {(p : A)})) p := charP_of_injective_ringHom he1 p
  have hff' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p (ResidueField (A ⧸ Ideal.span {(p : A)})) :=
    isFrobeniusFinite_of_ringEquiv p (RingEquiv.ofBijective e ⟨he1, he2⟩) hff
  have hp' : (p : A ⧸ Ideal.span {(p : A)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A)})) p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  obtain ⟨m, φ, hφ, hX⟩ := JacobianCriterion.cohenStructureTheoremCharP (p := p) (A ⧸ Ideal.span {(p : A)}) hA' hp' hff'
  refine ⟨ResidueField (A ⧸ Ideal.span {(p : A)}), inferInstance, inferInstance, m, φ, hff', hφ, fun i => ?_⟩
  rw [hmap]
  exact hX i

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
