import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.Coaction
import Mathlib.RingTheory.GradedAlgebra.Basic

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace WeightGradingCoaction

open AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension

variable {M : Type*} [AddCommGroup M] [DecidableEq M] {Λ : Type*} [CommRing Λ] {A : Type*} [CommRing A] [Algebra Λ A]
  (𝒜 : M → Submodule Λ A) [GradedAlgebra 𝒜]

noncomputable def gradingCoaction : A →+* AddMonoidAlgebra A M :=
  (DirectSum.toSemiring (fun l => (singleAddHom l).comp (𝒜 l).subtype.toAddMonoidHom)
    (by simp [one_def]) (fun {i j} ai aj => by simp [single_mul_single])).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem gradingCoaction_of_mem {a : A} {l : M} (ha : a ∈ 𝒜 l) : gradingCoaction 𝒜 a = single l a := by
  have e : (DirectSum.decomposeRingEquiv 𝒜) a = DirectSum.of (fun i => 𝒜 i) l ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  simp only [gradingCoaction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e, DirectSum.toSemiring_of]
  rfl

theorem coeff_gradingCoaction (a : A) (l : M) : (gradingCoaction 𝒜 a).coeff l = (DirectSum.decompose 𝒜 a l : A) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
    obtain ⟨x, hx⟩ := x
    rw [gradingCoaction_of_mem 𝒜 hx, coeff_single, Finsupp.single_apply]
    by_cases h : i = l
    · subst h; rw [if_pos rfl, DirectSum.decompose_of_mem_same 𝒜 hx]
    · rw [if_neg h, DirectSum.decompose_of_mem_ne 𝒜 hx h]
  | add a b ha hb => rw [map_add, coeff_add, Finsupp.add_apply, ha, hb, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add]

omit [DecidableEq M] [GradedAlgebra 𝒜] in
abbrev AwayQuotSpan (h y : A) := Localization.Away h ⧸ Ideal.span {algebraMap A (Localization.Away h) y}

section
variable (h : A) (dh : M) (hh : h ∈ 𝒜 dh) (y : A) (dy : M) (hy : y ∈ 𝒜 dy)
include hh hy

theorem localizationCoaction_algebraMap_of_mem : localizationCoaction (gradingCoaction 𝒜) h dh (gradingCoaction_of_mem 𝒜 hh) (Localization.Away h) (algebraMap A _ y) =
    single dy (algebraMap A _ y) := by
  rw [localizationCoaction_algebraMap, gradingCoaction_of_mem 𝒜 hy, mapCoeffRingHom_single]

noncomputable def awayQuotientCoaction : AwayQuotSpan h y →+* AddMonoidAlgebra (AwayQuotSpan h y) M :=
  quotientCoaction (localizationCoaction (gradingCoaction 𝒜) h dh (gradingCoaction_of_mem 𝒜 hh) (Localization.Away h)) _
    (mapCoeffRingHom_mk_apply_eq_zero_of_mem_span _ (fun g hg => ⟨dy, by rw [Set.mem_singleton_iff.mp hg]; exact localizationCoaction_algebraMap_of_mem 𝒜 h dh hh y dy hy⟩))

theorem awayQuotientCoaction_mk_algebraMap (a : A) : awayQuotientCoaction 𝒜 h dh hh y dy hy (Ideal.Quotient.mk _ (algebraMap A _ a)) =
    mapCoeffRingHom ((Ideal.Quotient.mk _).comp (algebraMap A (Localization.Away h))) (gradingCoaction 𝒜 a) := by
  rw [awayQuotientCoaction, quotientCoaction_mk, localizationCoaction_algebraMap, mapCoeffRingHom_mapCoeffRingHom]

theorem awayQuotientCoaction_mk_of_mem {a : A} {l : M} (ha : a ∈ 𝒜 l) : awayQuotientCoaction 𝒜 h dh hh y dy hy (Ideal.Quotient.mk _ (algebraMap A _ a)) =
    single l (Ideal.Quotient.mk _ (algebraMap A _ a)) := by
  rw [awayQuotientCoaction_mk_algebraMap, gradingCoaction_of_mem 𝒜 ha, mapCoeffRingHom_single, RingHom.comp_apply]

theorem awayQuotientCoaction_invSelf : awayQuotientCoaction 𝒜 h dh hh y dy hy (Ideal.Quotient.mk _ (IsLocalization.Away.invSelf h)) =
    single (-dh) (Ideal.Quotient.mk _ (IsLocalization.Away.invSelf h)) := by
  set I : AwayQuotSpan h y := Ideal.Quotient.mk _ (IsLocalization.Away.invSelf h) with hI
  set H : AwayQuotSpan h y := Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) h) with hH
  have hHI : H * I = 1 := by rw [hH, hI, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h1 : awayQuotientCoaction 𝒜 h dh hh y dy hy I * single dh H = 1 := by
    rw [hH, ← awayQuotientCoaction_mk_of_mem 𝒜 h dh hh y dy hy hh, ← map_mul, mul_comm, ← hH, hHI, map_one]
  have h2 : single dh H * single (-dh) I = 1 := by rw [single_mul_single, add_neg_cancel, hHI, ← one_def]
  calc awayQuotientCoaction 𝒜 h dh hh y dy hy I = awayQuotientCoaction 𝒜 h dh hh y dy hy I * (single dh H * single (-dh) I) := by rw [h2, mul_one]
    _ = single (-dh) I := by rw [← mul_assoc, h1, one_mul]

theorem exists_mem_mul_pow_eq_of_awayQuotientCoaction_eq {c : AwayQuotSpan h y} {l : M} (hc : awayQuotientCoaction 𝒜 h dh hh y dy hy c = single l c) :
    ∃ (k : ℕ) (a : A), a ∈ 𝒜 (l + k • dh) ∧
      c * Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (h ^ k)) = Ideal.Quotient.mk _ (algebraMap A _ a) := by
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj (Submonoid.powers h) c'
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp t.2
  refine ⟨k, (DirectSum.decompose 𝒜 b (l + k • dh) : A), SetLike.coe_mem _, ?_⟩
  have e1 : Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h) y}) c' *
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (h ^ k)) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) b) := by rw [← map_mul, hk, hbt]
  have e2 : (awayQuotientCoaction 𝒜 h dh hh y dy hy (Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h) y}) c' *
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) (h ^ k)))).coeff (l + k • dh) =
      (awayQuotientCoaction 𝒜 h dh hh y dy hy (Ideal.Quotient.mk _ (algebraMap A (Localization.Away h) b))).coeff (l + k • dh) := by
    rw [e1]
  rw [map_mul, hc, awayQuotientCoaction_mk_of_mem 𝒜 h dh hh y dy hy (SetLike.pow_mem_graded k hh), coeff_single_mul_single_add, awayQuotientCoaction_mk_algebraMap,
    coeff_mapCoeffRingHom, coeff_gradingCoaction, RingHom.comp_apply] at e2
  exact e2

theorem awayQuotientCoaction_comp_eq_of_algebraMap (h' : A) (dh' : M) (hh' : h' ∈ 𝒜 dh') (E : AwayQuotSpan h y →+* AwayQuotSpan h' y)
    (hE : ∀ a, E (Ideal.Quotient.mk _ (algebraMap A _ a)) = Ideal.Quotient.mk _ (algebraMap A _ a)) :
    (awayQuotientCoaction 𝒜 h' dh' hh' y dy hy).comp E = (mapCoeffRingHom E).comp (awayQuotientCoaction 𝒜 h dh hh y dy hy) := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers h)
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply]
  have e : E.comp ((Ideal.Quotient.mk _).comp (algebraMap A (Localization.Away h))) =
      (Ideal.Quotient.mk _).comp (algebraMap A (Localization.Away h')) := RingHom.ext fun a => hE a
  rw [hE, awayQuotientCoaction_mk_algebraMap, awayQuotientCoaction_mk_algebraMap, mapCoeffRingHom_mapCoeffRingHom, e]

end

end WeightGradingCoaction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
