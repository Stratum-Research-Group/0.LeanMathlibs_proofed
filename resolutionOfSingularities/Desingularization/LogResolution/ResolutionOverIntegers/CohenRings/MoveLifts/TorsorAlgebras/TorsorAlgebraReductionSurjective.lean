import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

variable {p : ℕ} [Fact p.Prime]

namespace ReductionSurjectivity

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K}

lemma reduction_surjective (c : ZariskiChart p π U) : Function.Surjective (reductionModPMonomial c) := by
  intro z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, y, h⟩ := (c.fch.modπ 1).1 s
  refine ⟨r, ?_⟩
  have h2 := congrArg (factorToModPMonomial p c.C) h
  rw [map_sub] at h2
  have hx : factorToModPMonomial p c.C (Ideal.Quotient.mk _ (c.C.monomial ^ 1 * y)) = 0 := by
    show Ideal.Quotient.mk _ (c.C.monomial ^ 1 * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [hx, sub_eq_zero] at h2
  rw [reductionModPMonomial, RingHom.comp_apply, ← h2]
  rfl

end ReductionSurjectivity

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ReductionSurjectivity in
theorem reducedChartAlgebraCondition (Λ : Type u) [CommRing Λ] : TorsorAlgebraFiniteType.{u} p Λ := by
  intro kb _ red m t ek K _ _ π U c hc J r' hA
  have : Algebra.FiniteType Λ c.A := (Subalgebra.fg_iff_finiteType _).mp hA
  have h0 : ((reductionModPMonomial c).comp (algebraMap Λ c.A)).FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ (reduction_surjective c))
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have e : (residueFieldToQuotient p ek hc).comp red = (reductionModPMonomial c).comp (algebraMap Λ c.A) :=
    RingHom.liftOfSurjective_comp _ _ _
  rw [← e] at h0
  have h2 : (residueFieldToQuotient p ek hc).FiniteType := RingHom.FiniteType.of_comp_finiteType h0
  show (residueFieldToTorsorAlgebra p c.C (residueFieldToQuotient p ek hc) J r').FiniteType
  unfold residueFieldToTorsorAlgebra
  refine RingHom.FiniteType.comp ?_ (RingHom.FiniteType.comp ?_ h2)
  · rw [RingHom.finiteType_algebraMap]
    exact IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (torsorDenominator p c.C J r')) _
  · rw [← MvPolynomial.algebraMap_eq, RingHom.finiteType_algebraMap]
    infer_instance

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
