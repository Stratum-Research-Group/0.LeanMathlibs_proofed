import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ComponentLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace AdicQuotient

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
    (e : K ≃+* L) (h : IsFrobeniusFinite p K) : IsFrobeniusFinite p L := by
  have heq : frobenius L p = (e : K →+* L).comp ((frobenius K p).comp (e.symm : L →+* K)) := by
    ext x; simp [frobenius_def, map_pow]
  unfold IsFrobeniusFinite
  rw [heq]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

theorem closedFiber_comp_spec_map_of_surjective {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
    (φ : A →+* A') (hφ : Function.Surjective φ) {X : Scheme.{u}} (f' : X ⟶ Spec (CommRingCat.of A')) :
    closedFiber (f' ≫ Spec.map (CommRingCat.ofHom φ)) = closedFiber f' := by
  ext x
  change (Spec.map (CommRingCat.ofHom φ)).base (f'.base x) = closedPoint A ↔ f'.base x = closedPoint A'
  rw [← CohenStructureAndGRings.LocalResolutionPropertyOfComplete.specMap_base_closedPoint_of_surjective φ hφ]
  exact ⟨fun h => PrimeSpectrum.comap_injective_of_surjective φ hφ h, fun h => by rw [h]⟩

end AdicQuotient

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.AdicQuotient in
theorem componentLogResolutionOfEqualAndMixedChar : ComponentLogResolutionOfEqualAndMixedChar.{u} := by
  intro hE hM p _ A _ _ _ hA _ hff X f hX hNo hP
  by_cases hp : (p : Γ(X, ⊤)) = 0
  swap
  · exact hM p A hA hff X f hX hNo hP hp
  obtain ⟨K, hKdef⟩ : ∃ K : Ideal A, K = Ideal.span {(p : A)} := ⟨_, rfl⟩
  have hpm : (p : A) ∈ maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hKle : K ≤ maximalIdeal A := by
    rw [hKdef, Ideal.span_singleton_le_iff_mem]; exact hpm
  have hKt : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hKle
  have : Nontrivial (A ⧸ K) := Ideal.Quotient.nontrivial_iff.2 hKt
  have hmk : Function.Surjective (Ideal.Quotient.mk K) := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ K) := IsLocalRing.of_surjective' (Ideal.Quotient.mk K) hmk
  have : IsLocalHom (Ideal.Quotient.mk K) := IsLocalHom.of_surjective _ hmk
  have hA' : IsAdicComplete (maximalIdeal (A ⧸ K)) (A ⧸ K) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk K) hmk]
    exact isAdicComplete_quotient_map _ hA K
  let e : ResidueField A →+* ResidueField (A ⧸ K) := ResidueField.map (Ideal.Quotient.mk K)
  have he1 : Function.Injective e := e.injective
  have he2 : Function.Surjective e := by
    intro y
    obtain ⟨a', rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, rfl⟩ := hmk a'
    exact ⟨IsLocalRing.residue A a, ResidueField.map_residue _ a⟩
  have : CharP (ResidueField (A ⧸ K)) p := charP_of_injective_ringHom he1 p
  have hff' : IsFrobeniusFinite p (ResidueField (A ⧸ K)) :=
    isFrobeniusFinite_of_ringEquiv p (RingEquiv.ofBijective e ⟨he1, he2⟩) hff
  have hp' : (p : A ⧸ K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk K) p, Ideal.Quotient.eq_zero_iff_mem, hKdef]
    exact Ideal.subset_span rfl
  let ψ := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom
  have hψp : ψ p = 0 := by rw [map_natCast]; exact hp
  have hKψ : ∀ a ∈ K, ψ a = 0 := by
    intro a ha
    rw [hKdef, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, hψp, mul_zero]
  let ψ' : A ⧸ K →+* Γ(X, ⊤) := Ideal.Quotient.lift K ψ hKψ
  have hψ' : ψ'.comp (Ideal.Quotient.mk K) = ψ := by ext a; rfl
  let f' : X ⟶ Spec (CommRingCat.of (A ⧸ K)) := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ')
  have hg0 : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) = f := by
    have h := Scheme.toSpecΓ_naturality f
    have : CommRingCat.ofHom ψ = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop := rfl
    rw [this, Spec.map_comp, ← Category.assoc, ← h, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have hff'f : f' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) = f := by
    rw [← hg0, ← hψ']
    simp only [f', Category.assoc, ← Spec.map_comp]
    rfl
  have hP' : IsProjectiveOver f' := by
    obtain ⟨N, j, hj, hjf⟩ := hP
    have hPN := NormalizationAndResolution.ProjectiveSpaceBaseChange.isPullback_projectiveSpaceOfDim (Ideal.Quotient.mk K) N
    let j' := hPN.lift j f' (by rw [hjf, hff'f])
    have hj'1 : j' ≫ NormalizationAndResolution.ProjectiveSpaceBaseChange.projectiveSpaceBaseChangeMap (Ideal.Quotient.mk K) N = j := hPN.lift_fst _ _ _
    have : IsClosedImmersion (NormalizationAndResolution.ProjectiveSpaceBaseChange.projectiveSpaceBaseChangeMap (Ideal.Quotient.mk K) N) :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hPN.flip
        (IsClosedImmersion.spec_of_surjective _ hmk)
    have : IsClosedImmersion (j' ≫ NormalizationAndResolution.ProjectiveSpaceBaseChange.projectiveSpaceBaseChangeMap (Ideal.Quotient.mk K) N) := by
      rw [hj'1]; exact hj
    have : IsClosedImmersion j' :=
      IsClosedImmersion.of_comp_isClosedImmersion j' (NormalizationAndResolution.ProjectiveSpaceBaseChange.projectiveSpaceBaseChangeMap (Ideal.Quotient.mk K) N)
    exact ⟨N, j', inferInstance, hPN.lift_snd _ _ _⟩
  have hfib : closedFiber f = closedFiber f' := by
    have h := closedFiber_comp_spec_map_of_surjective (Ideal.Quotient.mk K) hmk f'
    rwa [hff'f] at h
  rw [hfib]
  exact hE p (A ⧸ K) hA' hff' hp' X f' hX hNo hP'

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
