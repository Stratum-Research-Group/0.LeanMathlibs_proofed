import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.ChartMapSmoothness
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

attribute [local irreducible] Desingularization.FunctorialResolution.FormalTubes.dilatation

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

def dilatedGeneratorOfMem (h : MvPolynomial (Fin D.numBaseVars) k) {w : D.LocalizedParameterRing h} (hw : w ∈ D.dilatationCenter h) : D.chartDilatation h :=
  ⟨_, generator_mem_dilatation _ _ _ hw⟩

lemma parameter_pow_mul_dilatedGeneratorOfMem (h : MvPolynomial (Fin D.numBaseVars) k) {w : D.LocalizedParameterRing h} (hw : w ∈ D.dilatationCenter h) :
    algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) (D.localizedParameter h) ^ D.exponent * D.dilatedGeneratorOfMem h hw = algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) w := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, dilatedGeneratorOfMem]
  rw [mul_left_comm, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

set_option maxHeartbeats 2000000 in
lemma map_parameter_pow_mul_dilatedGenerator (h : MvPolynomial (Fin D.numBaseVars) k) {w : D.LocalizedParameterRing h} (hw : w ∈ D.dilatationCenter h) {R : Type*} [CommRing R]
    (f : D.chartDilatation h →+* R) :
    f (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) (D.localizedParameter h)) ^ D.exponent * f (D.dilatedGeneratorOfMem h hw) =
      f (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) w) := by
  rw [← map_pow, ← map_mul, D.parameter_pow_mul_dilatedGeneratorOfMem h hw]

lemma dilatedGenerator_parameter_pow_eq_one (h : MvPolynomial (Fin D.numBaseVars) k)
    (hw : algebraMap (D.LocalizedParameterRing h) (Localization.Away (D.localizedParameter h)) (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (D.parameterVariable ^ D.exponent)) *
      IsLocalization.Away.invSelf (D.localizedParameter h) ^ D.exponent ∈ D.chartDilatation h) :
    (⟨_, hw⟩ : D.chartDilatation h) = 1 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_one, map_pow]
  rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

def generatorSet (h : MvPolynomial (Fin D.numBaseVars) k) : Set (D.LocalizedParameterRing h) :=
  algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) '' ((rename Sum.inl : MvPolynomial (Fin D.numBaseVars) k →ₐ[k] D.ParameterPolynomialRing) '' (D.definingIdeal : Set _) ∪
    {D.parameterVariable ^ D.exponent})

lemma span_generatorSet (h : MvPolynomial (Fin D.numBaseVars) k) : Ideal.span (D.generatorSet h) = D.dilatationCenter h := by
  rw [generatorSet, dilatationCenter.eq_1, ← Ideal.map_span, Ideal.span_union, ← Ideal.map_span,
    Ideal.span_eq]

variable {h : MvPolynomial (Fin D.numBaseVars) k} {K K' : Type u} [Field K] [Field K']
  (ψx : MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h) →+* K)

def pointEvaluation : D.ParameterPolynomialRing →+* K := ((ψx.comp C).comp (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h))).comp (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h))

def baseLiftHom (ι : K →+* K') (fr : F →+* K') (a : Fin D.numBaseVars → K') : D.TargetPolynomialRing →+* K' :=
  eval₂Hom fr (fun v => Option.elim v (ι (D.pointEvaluation ψx D.parameterVariable)) (Sum.elim a (fun j => ι (ψx (X j)))))

variable {ψx} {ι : K →+* K'} {fr : F →+* K'} {a : Fin D.numBaseVars → K'}

lemma baseLiftHom_coordinate (hk : fr.comp (algebraMap k F) = ι.comp ((D.pointEvaluation ψx).comp C))
    (hl : ∀ l, fr (D.baseMap (X l)) + ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent * a l = ι (D.pointEvaluation ψx (X (Sum.inl l))))
    (p : D.ParameterPolynomialRing) : D.baseLiftHom ψx ι fr a (D.parameterSubstitution p) = ι (D.pointEvaluation ψx p) := by
  have key : (D.baseLiftHom ψx ι fr a).comp (D.parameterSubstitution : D.ParameterPolynomialRing →+* D.TargetPolynomialRing) =
      ι.comp (D.pointEvaluation ψx) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun hk c
      simpa [baseLiftHom, parameterSubstitution, MvPolynomial.algebraMap_eq] using hc
    · rintro (l | u)
      · simpa [baseLiftHom, parameterSubstitution] using hl l
      · cases u
        simp [baseLiftHom, parameterSubstitution, parameterVariable]
  exact RingHom.congr_fun key p

lemma isUnit_pointEvaluation_center : IsUnit (D.pointEvaluation ψx (D.localizingPolynomial h)) := by
  have hu : IsUnit (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (D.localizingPolynomial h)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact ((hu.map (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h))).map
    (C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h))).map ψx

def liftHom (hk : fr.comp (algebraMap k F) = ι.comp ((D.pointEvaluation ψx).comp C))
    (hl : ∀ l, fr (D.baseMap (X l)) + ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent * a l = ι (D.pointEvaluation ψx (X (Sum.inl l)))) :
    D.TargetLocalization h →+* K' :=
  IsLocalization.Away.lift (D.parameterSubstitution (D.localizingPolynomial h)) (g := D.baseLiftHom ψx ι fr a)
    (by rw [D.baseLiftHom_coordinate hk hl]; exact D.isUnit_pointEvaluation_center.map ι)

variable (hk : fr.comp (algebraMap k F) = ι.comp ((D.pointEvaluation ψx).comp C))
  (hl : ∀ l, fr (D.baseMap (X l)) + ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent * a l = ι (D.pointEvaluation ψx (X (Sum.inl l))))

lemma liftHom_algebraMap (z : D.TargetPolynomialRing) : D.liftHom hk hl (algebraMap D.TargetPolynomialRing (D.TargetLocalization h) z) = D.baseLiftHom ψx ι fr a z := by
  unfold liftHom
  exact IsLocalization.Away.lift_eq _ _ _

lemma liftHom_chartMap_algebraMap (x : D.LocalizedParameterRing h) :
    D.liftHom hk hl (D.chartMap h (C (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) x))) =
      ι (ψx (C (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) x))) := by
  have e : (D.liftHom hk hl).comp ((D.chartMap h).comp
        ((C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h)).comp
          (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h)))) =
      ι.comp (ψx.comp ((C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h)).comp
          (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h)))) := by
    apply IsLocalization.ringHom_ext (R := D.ParameterPolynomialRing) (Submonoid.powers (D.localizingPolynomial h))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply]
    rw [D.chartMap_C, D.liftHom_algebraMap hk hl, D.baseLiftHom_coordinate hk hl]
    rfl
  exact RingHom.congr_fun e x

lemma liftHom_comp_chartMap (hR2 : ∀ (i : MvPolynomial (Fin D.numBaseVars) k) (hi : i ∈ D.definingIdeal),
    D.liftHom hk hl (D.chartMap h (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)))) = ι (ψx (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi))))) :
    (D.liftHom hk hl).comp (D.chartMap h) = ι.comp ψx := by
  have hC : ((D.liftHom hk hl).comp (D.chartMap h)).comp
        (C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h)) =
      (ι.comp ψx).comp (C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h)) := by
    refine dilatation_ringHom_ext _ _ _ (D.generatorSet h) (D.span_generatorSet h) _ _ ?_ ?_
    · intro x
      exact D.liftHom_chartMap_algebraMap hk hl x
    · rintro w ⟨q, hq, rfl⟩
      rcases hq with ⟨i, hi, rfl⟩ | hq
      · exact hR2 i hi
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        simp only [RingHom.comp_apply]
        rw [D.dilatedGenerator_parameter_pow_eq_one h, map_one, map_one, map_one, map_one, map_one]
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun hC c
  · intro j
    simp only [RingHom.comp_apply]
    rw [D.chartMap_X, D.liftHom_algebraMap hk hl]
    simp [baseLiftHom]

lemma lift_relation_of_parameter_ne_zero (hT : ι (D.pointEvaluation ψx D.parameterVariable) ^ D.exponent ≠ 0) (i : MvPolynomial (Fin D.numBaseVars) k) (hi : i ∈ D.definingIdeal) :
    D.liftHom hk hl (D.chartMap h (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)))) =
      ι (ψx (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)))) := by
  have hw := D.rename_mem_dilatationIdeal h hi
  have h1 := D.map_parameter_pow_mul_dilatedGenerator h hw (((D.liftHom hk hl).comp (D.chartMap h)).comp
    (C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h)))
  have h2 := D.map_parameter_pow_mul_dilatedGenerator h hw ((ι.comp ψx).comp
    (C : D.chartDilatation h →+* MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h)))
  simp only [RingHom.comp_apply] at h1 h2
  rw [D.liftHom_chartMap_algebraMap hk hl, D.liftHom_chartMap_algebraMap hk hl] at h1
  exact mul_left_cancel₀ hT (h1.trans h2.symm)

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
