import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.FiberCharts
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

lemma baseIdeal_fg : D.kernelIdeal.FG := by
  unfold kernelIdeal
  exact (Submodule.fg_span (Set.finite_range _)).sup (Submodule.fg_span (Set.finite_singleton _))

lemma chartIdeal_fg (h : MvPolynomial (Fin D.numBaseVars) k) : (D.centerIdeal h).FG := by
  unfold centerIdeal
  exact D.baseIdeal_fg.map _

lemma quotientMap_finitePresentation (hF : (algebraMap k F).Smooth) (h : MvPolynomial (Fin D.numBaseVars) k) :
    (D.quotientMap h).FinitePresentation := by
  have hφ := (D.ambientMap_smooth hF h).finitePresentation
  have hmk : (Ideal.Quotient.mk (D.centerIdeal h)).FinitePresentation :=
    RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact D.chartIdeal_fg h)
  have hcomp : ((D.quotientMap h).comp (Ideal.Quotient.mk (D.dilatationCenter h))).FinitePresentation := by
    rw [Ideal.quotientMap_comp_mk]
    exact hmk.comp hφ
  exact RingHom.FinitePresentation.of_comp_finiteType _ hcomp
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective)

lemma quotientMap_smooth (hF : (algebraMap k F).Smooth) (h : MvPolynomial (Fin D.numBaseVars) k) (hc1 : (D.baseToFiber h).Smooth) :
    (D.quotientMap h).Smooth := by
  exact RingHom.smooth_def.mpr ⟨D.quotientMap_formallySmooth h hc1, D.quotientMap_finitePresentation hF h⟩

lemma dilatationMap_eq (h : MvPolynomial (Fin D.numBaseVars) k) :
    D.dilatationToDilatedSubring h = Desingularization.FunctorialResolution.DilatationSmoothness.dilatationMap (D.toBaseLocalization h) (D.localizedParameter h) D.exponent (D.dilatationCenter h) (D.centerIdeal h) (D.dilatationCenter_le_comap h) := rfl

lemma dilatationParameter_mem_nonZeroDivisors (h : MvPolynomial (Fin D.numBaseVars) k) : D.localizedParameter h ∈ nonZeroDivisors (D.LocalizedParameterRing h) := by
  exact algebraMap_mem_nonZeroDivisors_of_isLocalization
    (Submonoid.powers ((rename Sum.inl) h : D.ParameterPolynomialRing))
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero _))

theorem chartMap_smooth (hF : (algebraMap k F).Smooth) (h : MvPolynomial (Fin D.numBaseVars) k) (hc1 : (D.baseToFiber h).Smooth) :
    (D.chartMap h).Smooth := by
  have hd : (D.dilatationToDilatedSubring h).Smooth := by
    rw [D.dilatationMap_eq h]
    exact Desingularization.FunctorialResolution.DilatationSmoothness.dilatationMap_smooth _ _
      (D.toBaseLocalization h) (D.localizedParameter h) D.exponent (D.dilatationCenter h) (D.centerIdeal h)
      (D.dilatationCenter_le_comap h) inferInstance (D.dilatationParameter_mem_nonZeroDivisors h)
      (D.parameter_pow_mem_dilatationIdeal h) (D.ambientMap_smooth hF h) (D.quotientMap_smooth hF h hc1)
  unfold chartMap
  exact RingHom.Smooth.comp (smooth_mvPolynomial_map _ hd _)
    (RingHom.Smooth.of_bijective (D.polynomialToTarget_bijective h))

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
