import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LogResolutionOfRegularIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.HironakaResolution.Blowup.BlowupProper
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace PrincipalTransformColon

theorem colon_colon_eq_self_of_le {R : Type u} [CommRing R] (P I : Ideal R) (h : I ≤ P) :
    P.colon ((P.colon (I : Set R) : Ideal R) : Set R) = P := by
  apply le_antisymm
  · intro x hx
    have h1 : (1 : R) ∈ P.colon (I : Set R) :=
      Submodule.mem_colon.2 fun i hi => by rw [one_smul]; exact h hi
    have h2 := Submodule.mem_colon.1 hx 1 h1
    rwa [smul_eq_mul, mul_one] at h2
  · intro x hx
    refine Submodule.mem_colon.2 fun y _ => ?_
    rw [smul_eq_mul]
    exact P.mul_mem_right _ hx

theorem colon_colon_eq_top_of_not_le {R : Type u} [CommRing R] (P I : Ideal R) (hP : P.IsPrime) (h : ¬ I ≤ P) :
    P.colon ((P.colon (I : Set R) : Ideal R) : Set R) = ⊤ := by
  obtain ⟨i, hi, hiP⟩ := SetLike.not_le_iff_exists.1 h
  rw [Ideal.eq_top_iff_one]
  refine Submodule.mem_colon.2 fun y hy => ?_
  rw [one_smul]
  have h1 := Submodule.mem_colon.1 hy i hi
  rw [smul_eq_mul] at h1
  exact (hP.mem_or_mem h1).resolve_right hiP

theorem stalkIdeal_colon {Y : Scheme.{u}} [IsLocallyNoetherian Y] (a l : Y.IdealSheafData) (y : Y) :
    stalkIdeal (ColonIdeal.colon a l) y = (stalkIdeal a y).colon ((stalkIdeal l y : Ideal _) : Set _) := by
  obtain ⟨U, hy⟩ := Y.exists_affineOpens_mem y
  rw [InvertibleIdealPullback.stalkIdeal_eq_map_germ _ y U hy, InvertibleIdealPullback.stalkIdeal_eq_map_germ _ y U hy, InvertibleIdealPullback.stalkIdeal_eq_map_germ _ y U hy,
    ColonIdeal.colon_ideal]
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hy).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  exact ColonIdeal.map_colon_of_fg (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ _ (IsNoetherian.noetherian _)

theorem stalkIdeal_eq_top_or_isPrime_of_smooth {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (C : X.IdealSheafData)
    (hC : Smooth (C.subschemeι ≫ p)) (x : X) : stalkIdeal C x = ⊤ ∨ (stalkIdeal C x).IsPrime := by
  by_cases hx : x ∈ C.support
  · right
    have hx' : x ∈ Set.range C.subschemeι := by rw [C.range_subschemeι]; exact hx
    obtain ⟨z, rfl⟩ := hx'
    have := Desingularization.LogResolution.CharZeroEmbeddedResolution.smooth_isDomain_stalk (C.subschemeι ≫ p) hC z
    rw [← InvertibleIdealStalks.ker_subschemeι_stalkMap C z]
    exact RingHom.ker_isPrime _
  · left
    by_contra h
    exact hx ((memSupportIffStalkIdealNeTop X C x).2 h)

theorem stalkIdeal_colon_colon {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k))
    (C H : X.IdealSheafData) (hC : Smooth (C.subschemeι ≫ p)) (x : X) :
    (stalkIdeal H x ≤ stalkIdeal C x → stalkIdeal (ColonIdeal.colon C (ColonIdeal.colon C H)) x = stalkIdeal C x) ∧
      (¬ stalkIdeal H x ≤ stalkIdeal C x → stalkIdeal (ColonIdeal.colon C (ColonIdeal.colon C H)) x = ⊤) := by
  rw [stalkIdeal_colon, stalkIdeal_colon]
  refine ⟨colon_colon_eq_self_of_le _ _, fun h => ?_⟩
  rcases stalkIdeal_eq_top_or_isPrime_of_smooth p C hC x with h1 | h1
  · exact absurd (h1 ▸ le_top) h
  · exact colon_colon_eq_top_of_not_le _ _ h1 h

theorem le_colon_colon {X : Scheme.{u}} [IsLocallyNoetherian X] (C H : X.IdealSheafData) :
    H ≤ ColonIdeal.colon C (ColonIdeal.colon C H) := by
  rw [Scheme.IdealSheafData.le_def]
  intro U s hs
  rw [ColonIdeal.colon_ideal, ColonIdeal.colon_ideal]
  refine Submodule.mem_colon.2 fun y hy => ?_
  have h1 := Submodule.mem_colon.1 hy s hs
  rw [smul_eq_mul] at h1 ⊢
  rwa [mul_comm]

end PrincipalTransformColon

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrincipalTransformColon in
theorem existsPrincipalTransform : ExistsPrincipalTransform.{u} := by
  intro k _ _ X p _ _ _ X' f C hf hC H hH
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hft : LocallyOfFiniteType f := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hf
  have hX' : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f
  set K : X.IdealSheafData := ColonIdeal.colon C (ColonIdeal.colon C H) with hK
  have hpos : ∀ x' : X', stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x') →
      stalkIdeal (K.comap f) x' = stalkIdeal (C.comap f) x' := fun x' h => by
    rw [InvertibleIdealPullback.stalkIdeal_comap, InvertibleIdealPullback.stalkIdeal_comap, (stalkIdeal_colon_colon p C H hC (f.base x')).1 h]
  have hneg : ∀ x' : X', ¬ stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x') →
      stalkIdeal (K.comap f) x' = ⊤ := fun x' h => by
    rw [InvertibleIdealPullback.stalkIdeal_comap, (stalkIdeal_colon_colon p C H hC (f.base x')).2 h, Ideal.map_top]
  have hEC : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (K.comap f) := by
    refine (isInvertibleAt_iff_isEffectiveCartier X' _).1 fun x' => ?_
    by_cases h : stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x')
    · have h1 := (isInvertibleAt_iff_isEffectiveCartier X' _).2 hf.1 x'
      unfold IsInvertibleAt at h1 ⊢
      rwa [hpos x' h]
    · unfold IsInvertibleAt
      rw [hneg x' h]
      exact ⟨1, one_mem _, by rw [Ideal.span_singleton_one]⟩
  have hle : H.comap f ≤ K.comap f := Scheme.IdealSheafData.comap_mono f (le_colon_colon C H)
  obtain ⟨H', hH'⟩ := exists_eq_mul_of_le_effectiveCartier X' (H.comap f) (K.comap f) hEC hle
  refine ⟨H', fun x' => ?_, ?_⟩
  · rw [hH', InvertibleStalkIdeal.stalkIdeal_mul]
    by_cases h : stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x')
    · rw [if_pos h, hpos x' h]
    · rw [if_neg h, hneg x' h]
  · have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hf hH
    rw [hH'] at h1
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul h1

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
