import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.QuotientCoactionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedLocalizationAwayQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentDegreeZero
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded
open AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction MvPolynomial
universe u

variable {Λ : Type u} [CommRing Λ] {r N c n : ℕ} (w : Fin r ⊕ Fin N → (Fin n → ℤ)) (f : Fin c → PresentationRing Λ r N)
  (δ : PresentationRing Λ r N) (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (hδ : IsWeightedHomogeneous w δ 0)

noncomputable def torusCoaction : LocalizedQuotientRing f δ →+* AddMonoidAlgebra (LocalizedQuotientRing f δ) (Fin n → ℤ) := coaction w f δ hf 0 hδ

theorem torusCoaction_of_isWeightedHomogeneous {a : PresentationRing Λ r N} {e : Fin n → ℤ} (ha : IsWeightedHomogeneous w a e) :
    torusCoaction w f δ hf hδ (toLocalizedQuotient f δ a) = single e (toLocalizedQuotient f δ a) :=
  (coaction_toQuotientAway w f δ hf 0 hδ a).trans (polynomialCoaction_of_isWeightedHomogeneous w f δ a e ha)

theorem algebraMap_eq_toLocalizedQuotient_C (a : Λ) : algebraMap Λ (LocalizedQuotientRing f δ) a = toLocalizedQuotient f δ (C a) := rfl

theorem torusCoaction_algebraMap (a : Λ) :
    torusCoaction w f δ hf hδ (algebraMap Λ (LocalizedQuotientRing f δ) a) = single 0 (algebraMap Λ (LocalizedQuotientRing f δ) a) := by
  rw [algebraMap_eq_toLocalizedQuotient_C]
  exact torusCoaction_of_isWeightedHomogeneous w f δ hf hδ (isWeightedHomogeneous_C w a)

theorem torusCoaction_natCast (p : ℕ) : torusCoaction w f δ hf hδ (p : LocalizedQuotientRing f δ) = single 0 (p : LocalizedQuotientRing f δ) := by
  have h := torusCoaction_algebraMap w f δ hf hδ (p : Λ)
  rwa [map_natCast] at h

theorem torusCoaction_counit (x : LocalizedQuotientRing f δ) : ((torusCoaction w f δ hf hδ x).coeff.sum fun _ a => a) = x :=
  sum_coeff_coaction_eq w f δ hf 0 hδ x

theorem torusCoaction_coassoc (x : LocalizedQuotientRing f δ) (m : Fin n → ℤ) :
    torusCoaction w f δ hf hδ ((torusCoaction w f δ hf hδ x).coeff m) = single m ((torusCoaction w f δ hf hδ x).coeff m) :=
  coaction_coeff_coaction w f δ hf 0 hδ x m

theorem mapRingHom_torusCoaction_natCast_eq_zero (p : ℕ) (J : Ideal (LocalizedQuotientRing f δ)) (hp : (p : LocalizedQuotientRing f δ) ∈ J) :
    mapRingHom (Fin n → ℤ) (Ideal.Quotient.mk J) (torusCoaction w f δ hf hδ (p : LocalizedQuotientRing f δ)) = 0 := by
  rw [torusCoaction_natCast, mapRingHom_single, Ideal.Quotient.eq_zero_iff_mem.2 hp, single_zero]

theorem span_natCast_le_ker_torusCoaction (p : ℕ) : Ideal.span {(p : LocalizedQuotientRing f δ)} ≤ RingHom.ker ((mapRingHom (Fin n → ℤ)
    (Ideal.Quotient.mk (Ideal.span {(p : LocalizedQuotientRing f δ)}))).comp (torusCoaction w f δ hf hδ)) := by
  apply span_le_ker_of_forall_mem
  intro g hg
  rw [Set.mem_singleton_iff.1 hg]
  exact mapRingHom_torusCoaction_natCast_eq_zero w f δ hf hδ p _ (Ideal.subset_span (Set.mem_singleton _))

theorem mapRingHom_torusCoaction_eq_single_zero_of_sq_sub_mem (p : ℕ) (ε : LocalizedQuotientRing f δ) (hε : ε ^ 2 - ε ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)}) :
    mapRingHom (Fin n → ℤ) (Ideal.Quotient.mk (Ideal.span {(p : LocalizedQuotientRing f δ)})) (torusCoaction w f δ hf hδ ε) =
      single 0 (Ideal.Quotient.mk (Ideal.span {(p : LocalizedQuotientRing f δ)}) ε) := by
  have hI := span_natCast_le_ker_torusCoaction w f δ hf hδ p
  let _ : GradedRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.coactionComponent (quotientCoaction _ (torusCoaction w f δ hf hδ) hI)) :=
    gradedRingOfCoaction _ (quotientCoaction_counit hI (torusCoaction_counit w f δ hf hδ)) (quotientCoaction_coassoc hI (torusCoaction_coassoc w f δ hf hδ))
  have hid : IsIdempotentElem (Ideal.Quotient.mk (Ideal.span {(p : LocalizedQuotientRing f δ)}) ε) := by
    show _ * _ = _
    rw [← map_mul, ← sub_eq_zero, ← RingHom.map_sub, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
    exact hε
  have h0 := IdempotentsUnderCoaction.idempotentMemDegreeZero.{u} (LocalizedQuotientRing f δ ⧸ Ideal.span {(p : LocalizedQuotientRing f δ)}) n
    (AddSubgroup (LocalizedQuotientRing f δ ⧸ Ideal.span {(p : LocalizedQuotientRing f δ)})) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.coactionComponent (quotientCoaction _ (torusCoaction w f δ hf hδ) hI)) _ hid
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.mem_coactionComponent_iff, quotientCoaction_mk] at h0
  exact h0

theorem span_natCast_one_sub_le_ker_torusCoaction (p : ℕ) (ε : LocalizedQuotientRing f δ) (hε : ε ^ 2 - ε ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)}) :
    Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε} ≤ RingHom.ker ((mapRingHom (Fin n → ℤ)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε}))).comp (torusCoaction w f δ hf hδ)) := by
  have hle : Ideal.span {(p : LocalizedQuotientRing f δ)} ≤ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε} :=
    Ideal.span_mono (by simp)
  have hfac : mapRingHom (Fin n → ℤ) (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε})) =
      (mapRingHom _ (Ideal.Quotient.factor hle)).comp (mapRingHom _ (Ideal.Quotient.mk _)) := by
    rw [← mapRingHom_comp, Ideal.Quotient.factor_comp_mk]
  have h1 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε}) ε = 1 :=
    IdempotentsUnderCoaction.idempotentComponentMk_self f δ p ε
  apply span_le_ker_of_forall_mem
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact mapRingHom_torusCoaction_natCast_eq_zero w f δ hf hδ p _ (Ideal.subset_span (by simp))
  · rw [RingHom.map_sub, map_one, RingHom.map_sub, map_one, hfac, RingHom.comp_apply, mapRingHom_torusCoaction_eq_single_zero_of_sq_sub_mem w f δ hf hδ p ε hε,
      mapRingHom_single, Ideal.Quotient.factor_mk, h1, ← AddMonoidAlgebra.one_def, sub_self]

noncomputable def componentCoaction (p : ℕ) (ε : LocalizedQuotientRing f δ) (hε : ε ^ 2 - ε ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)}) :
    IdempotentComponentModP f δ p ε →+* AddMonoidAlgebra (IdempotentComponentModP f δ p ε) (Fin n → ℤ) :=
  quotientCoaction _ (torusCoaction w f δ hf hδ) (span_natCast_one_sub_le_ker_torusCoaction w f δ hf hδ p ε hε)

theorem componentCoaction_idempotentComponentMk (p : ℕ) (ε : LocalizedQuotientRing f δ) (hε : ε ^ 2 - ε ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)}) (s : LocalizedQuotientRing f δ) :
    componentCoaction w f δ hf hδ p ε hε (idempotentComponentMk f δ p ε s) = mapRingHom (Fin n → ℤ) (idempotentComponentMk f δ p ε) (torusCoaction w f δ hf hδ s) :=
  quotientCoaction_mk _ s

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded
