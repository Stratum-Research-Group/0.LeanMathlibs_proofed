import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.RegularParameterSystem
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace GeneralizationPrimeSnc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem generalizationPrime_congr {X : Scheme.{u}} {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x) (e : y = y') : generalizationPrime h = generalizationPrime h' := by
  subst e
  rfl

theorem stalkIdeal_closureOfPoint_eq_generalizationPrime (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (P : S.IdealSheafData) {m : ℕ}
    (D : Fin m → Set (Subalgebra k K)) (x : S) {n : ℕ} (r : Fin n → S.presheaf.stalk x) (hrp : ∀ j, Prime (r j))
    (J : Finset (Fin n)) (N' : ℕ)
    (hJ : stalkToField M x ((∏ j ∈ J, r j) ^ N') ∈ spanIn (M.point x) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (M.idealOfSheaf P) D (M.point x)))
    (y : S) (hyD : M.point y ∈ ⋃ i, D i) (hdvr : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y)) (h : y ⤳ x) :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (closureOfPoint M (M.point y))) x = generalizationPrime h ∧
      ∃ j, generalizationPrime h = Ideal.span {r j} := by
  refine ⟨hK.2.1 S _ y x (closureOfPoint_point M y).symm h, ?_⟩
  have hmem : (∏ j ∈ J, r j) ^ N' ∈ generalizationPrime h :=
    mem_of_stalkToField_mem_spanIn_boundaryIdeal M P D x (generalizationPrime h) (fun a b _ hb => Ideal.mul_mem_left _ a
      ((mem_generalizationPrime_iff hB M h b).2 (hb.2 (M.point y) hyD (SncBoundaryTransfer.point_le_of_specializes M h)).2)) _ hJ
  have hp := generalizationPrime_isPrime h
  obtain ⟨j, -, hj⟩ := (hp.prod_mem_iff).1 (hp.mem_of_pow_mem _ hmem)
  exact ⟨j, generalizationPrime_eq_span_of_isDVRSubalgebra hK hB M h hdvr (hrp j) hj⟩

end GeneralizationPrimeSnc

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.GeneralizationPrimeSnc Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts in
theorem isLSncAtOfSncDOfIsPrincipalAt_of_specAxioms (k : Type u) [CommRing k] [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : IsLSncAtOfSncDOfIsPrincipalAt k := by
  classical
  intro K _ _ S _ M P N e _ hinj he m D hD x hprin hsnc
  have hK := stalk_generalization_correspondence.{u}
  obtain ⟨hreg, n, r, hr, hrp, hrd, J, N', hJ⟩ := exists_regularParameterSystem_of_isSncAt M _ x hsnc.1
  choose y hy using fun j => (he j).1
  have hyD : ∀ j, M.point (y j) ∈ ⋃ i, D i := fun j => by rw [hD, hy]; exact ⟨j, rfl⟩
  have hydvr : ∀ j, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point (y j)) := fun j => by rw [hy]; exact (he j).2.1
  have hyinj : Function.Injective y := fun a b hab => hinj (by rw [← hy, ← hy, hab])
  have hyoff : ∀ j, y j ∉ P.support := fun j => (one_mem_idealOfSheaf_iff_not_mem_support M P (y j)).1 (by rw [hy]; exact (he j).2.2)
  have hmemD : ∀ j, x ∈ closureOfPoint M (e j) → ∃ (t : S) (ht : t ⤳ x), y j = t ∧
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (closureOfPoint M (e j))) x = generalizationPrime ht ∧
        ∃ i, generalizationPrime ht = Ideal.span {r i} := by
    intro j hj
    rw [← hy j] at hj ⊢
    have h := (mem_closureOfPoint_point_iff M x (y j)).1 hj
    obtain ⟨h1, h2⟩ := stalkIdeal_closureOfPoint_eq_generalizationPrime hK hB M P D x r hrp J N' hJ (y j) (hyD j) (hydvr j) h
    exact ⟨y j, h, rfl, h1, h2⟩
  refine ⟨?_, fun _ => isStrictNormalCrossingsFamilyAt_of_generalizationPrime hK _ x hreg n r hr (fun j t => y j = t)
    (fun i i' t h1 h2 => hyinj (h1.trans h2.symm)) hmemD⟩
  obtain ⟨⟨g0, hg0⟩⟩ := (isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms k hB K S M P x).1 hprin
  have hg0' : stalkIdeal P x = Ideal.span {g0} := hg0
  have hdvd : g0 ∣ (∏ j ∈ J, r j) ^ N' := by
    rw [← Ideal.mem_span_singleton, ← hg0']
    exact mem_of_stalkToField_mem_spanIn_boundaryIdeal M P D x _ (fun a b ha _ => Ideal.mul_mem_right _ _ ha) _ hJ
  choose η hη eη using fun i => hK.2.2.2.1 S x _ ((Ideal.span_singleton_prime (hrp i).ne_zero).2 (hrp i))
  have hηinj : ∀ i i', η i = η i' → i = i' := by
    intro i i' h
    by_contra hne
    have e1 : Ideal.span {r i} = Ideal.span {r i'} := by
      rw [← eη i, ← eη i']
      exact generalizationPrime_congr _ _ h
    exact hrd i i' hne (Ideal.span_singleton_le_span_singleton.1 e1.ge)
  obtain ⟨q, ⟨eqv⟩⟩ := Finite.exists_equiv_fin {i : Fin n // r i ∣ g0}
  have hηZ : ∀ j, η (eqv.symm j).1 ∈ P.support := fun j =>
    (mem_support_iff_mem_generalizationPrime P (hη _) g0 hg0').2 (by rw [eη]; exact Ideal.mem_span_singleton.2 (eqv.symm j).2)
  have := isNoetherian_of_functionFieldModel M
  obtain ⟨q', e', -, he', hcov⟩ := exists_finite_generic_points_of_isClosed S (P.support : Set S) P.support.isClosed
  have hT : IsClosed (⋃ j ∈ {j | ¬ e' j ⤳ x}, closure {e' j}) :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) (fun _ _ => isClosed_closure)
  refine ⟨q, fun j => ⟨closure {η (eqv.symm j).1}, isClosed_closure⟩, ⟨_, hT.isOpen_compl⟩, ?_, ?_, ?_⟩
  · intro hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
    exact hj (specializes_iff_mem_closure.2 hxj)
  · ext z
    constructor
    · rintro ⟨hz, hzU⟩
      refine ⟨?_, hzU⟩
      obtain ⟨j, hj⟩ := hcov z hz
      have hjx : e' j ⤳ x := by
        by_contra hne
        exact hzU (Set.mem_biUnion (show j ∈ {j | ¬ e' j ⤳ x} from hne) (specializes_iff_mem_closure.1 hj))
      have hg : g0 ∈ generalizationPrime hjx := (mem_support_iff_mem_generalizationPrime P hjx g0 hg0').1 (he' j).1
      obtain ⟨i, hi1, hi2⟩ := exists_dvd_mem_of_dvd_finset_prod_pow (generalizationPrime hjx) (generalizationPrime_isPrime hjx) r hrp J N' g0 hdvd hg
      have hs : η i ⤳ e' j :=
        (generalizationPrime_le_iff hK hjx (hη i)).1 (by rw [eη]; exact (Ideal.span_singleton_le_iff_mem _).2 hi2)
      refine Set.mem_iUnion.2 ⟨eqv ⟨i, hi1⟩, ?_⟩
      show z ∈ closure {η (eqv.symm (eqv ⟨i, hi1⟩)).1}
      rw [Equiv.symm_apply_apply]
      exact specializes_iff_mem_closure.1 (hs.trans hj)
    · rintro ⟨hz, hzU⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
      exact ⟨(specializes_iff_mem_closure.2 hj).mem_closed P.support.isClosed (hηZ j), hzU⟩
  · have hgen : Function.Injective (Fin.append (fun j => η (eqv.symm j).1) y) :=
      Fin.append_injective_iff.2 ⟨fun a b hab => eqv.symm.injective (Subtype.ext (hηinj _ _ hab)), hyinj,
        fun i j hij => hyoff j (hij ▸ hηZ i)⟩
    refine isStrictNormalCrossingsFamilyAt_of_generalizationPrime hK _ x hreg n r hr (fun i t => Fin.append (fun j => η (eqv.symm j).1) y i = t)
      (fun i i' t h1 h2 => hgen (h1.trans h2.symm)) ?_
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro _
      refine ⟨η (eqv.symm j).1, hη _, Fin.append_left _ _ j, ?_, (eqv.symm j).1, eη _⟩
      rw [Fin.append_left]
      exact hK.2.1 S _ _ x isGenericPoint_closure (hη _)
    · intro hj
      rw [Fin.append_right] at hj
      obtain ⟨t, ht, h1, h2, h3⟩ := hmemD j hj
      refine ⟨t, ht, (Fin.append_right _ _ j).trans h1, ?_, h3⟩
      rw [Fin.append_right]
      exact h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
