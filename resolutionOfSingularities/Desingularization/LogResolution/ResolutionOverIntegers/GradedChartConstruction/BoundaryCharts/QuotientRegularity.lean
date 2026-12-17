import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KernelInMaximalIdealSquare
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace QuotientRegularity

open IsLocalRing

universe u

theorem localRingHom_quotient_surjective {A : Type u} [CommRing A] (y : A) (Q : Ideal (A ⧸ Ideal.span {y})) [Q.IsPrime] :
    Function.Surjective (Localization.localRingHom (Q.comap (Ideal.Quotient.mk _)) Q (Ideal.Quotient.mk _) rfl) :=
  RingHom.surjective_localRingHom_of_surjective _ Ideal.Quotient.mk_surjective Q

theorem ker_localRingHom_quotient_le_span {A : Type u} [CommRing A] (y : A) (Q : Ideal (A ⧸ Ideal.span {y})) [Q.IsPrime] :
    RingHom.ker (Localization.localRingHom (Q.comap (Ideal.Quotient.mk _)) Q (Ideal.Quotient.mk _) rfl) ≤
      Ideal.span {algebraMap A (Localization.AtPrime (Q.comap (Ideal.Quotient.mk (Ideal.span {y})))) y} := by
  intro z hz
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Q.comap (Ideal.Quotient.mk (Ideal.span {y}))).primeCompl z
  rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨t, ht⟩, hta⟩ := hz
  obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hta
  obtain ⟨c, hc⟩ := hta
  have ht' : t' ∈ (Q.comap (Ideal.Quotient.mk (Ideal.span {y}))).primeCompl := ht
  rw [Ideal.mem_span_singleton']
  refine ⟨IsLocalization.mk' _ c (⟨t', ht'⟩ * s), ?_⟩
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq]
  congr 1
  simp only [Submonoid.coe_mul]
  rw [mul_comm y c, hc]
  ring

theorem not_mem_maximalIdeal_sq_of_ker_le_span {T T' : Type*} [CommRing T] [CommRing T'] [IsRegularLocalRing T]
    [IsRegularLocalRing T'] (f : T →+* T') (hf : Function.Surjective f) {x : T} (hx0 : x ≠ 0) (hxk : f x = 0)
    (hk : RingHom.ker f ≤ Ideal.span {x}) : x ∉ maximalIdeal T ^ 2 := by
  intro hx
  have h := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare.ker_eq_bot_of_le_maximalIdeal_sq f hf (hk.trans ((Ideal.span_singleton_le_iff_mem _).2 hx))
  have hmem : x ∈ RingHom.ker f := hxk
  rw [h, Ideal.mem_bot] at hmem
  exact hx0 hmem

theorem isRegularLocalRing_quotient_of_map_not_mem_sq {R T : Type*} [CommRing R] [CommRing T] [IsRegularLocalRing R] [IsLocalRing T]
    (φ : R →+* T) [IsLocalHom φ] {f : R} (hf : f ∈ maximalIdeal R) (hφ : φ f ∉ maximalIdeal T ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {f}) := by
  refine IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hf (fun h => hφ ?_)
  have hm : (maximalIdeal R).map φ ≤ maximalIdeal T := Ideal.map_le_iff_le_comap.2 (by
    intro z hz; exact (map_mem_nonunits_iff φ z).2 hz)
  have hsq : (maximalIdeal R ^ 2).map φ ≤ maximalIdeal T ^ 2 := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono hm 2
  exact hsq (Ideal.mem_map_of_mem φ h)

end QuotientRegularity

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
