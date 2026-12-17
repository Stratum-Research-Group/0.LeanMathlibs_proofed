import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.PolynomialIsomorphism
import Desingularization.FunctorialResolution.DilatationSmoothness.SmoothnessOfDilatations
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

abbrev BaseChart (h : MvPolynomial (Fin D.numBaseVars) k) : Type u := Localization.Away (Ideal.Quotient.mk D.definingIdeal h)

def coordinateQuotientHom : MvPolynomial (Fin D.numBaseVars) k ⧸ D.definingIdeal →+* F := Ideal.Quotient.lift D.definingIdeal D.baseMap.toRingHom D.baseMap_eq_zero_of_mem

abbrev FiberChart (h : MvPolynomial (Fin D.numBaseVars) k) : Type u := Localization.Away (D.coordinateQuotientHom (Ideal.Quotient.mk D.definingIdeal h))

def baseToFiber (h : MvPolynomial (Fin D.numBaseVars) k) : D.BaseChart h →+* D.FiberChart h :=
  Localization.awayMap D.coordinateQuotientHom (Ideal.Quotient.mk D.definingIdeal h)

lemma coordinateQuotientHom_mk (p : MvPolynomial (Fin D.numBaseVars) k) : D.coordinateQuotientHom (Ideal.Quotient.mk D.definingIdeal p) = D.baseMap p := rfl

abbrev quotientMap (h : MvPolynomial (Fin D.numBaseVars) k) : D.LocalizedParameterRing h ⧸ D.dilatationCenter h →+* D.BaseLocalization h ⧸ D.centerIdeal h :=
  Ideal.quotientMap (D.centerIdeal h) (D.toBaseLocalization h) (D.dilatationCenter_le_comap h)

lemma rename_mem_dilatationIdeal (h : MvPolynomial (Fin D.numBaseVars) k) {i : MvPolynomial (Fin D.numBaseVars) k} (hi : i ∈ D.definingIdeal) :
    algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl i) ∈ D.dilatationCenter h := by
  unfold dilatationCenter
  exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hi))

lemma parameter_pow_mem_dilatationIdeal (h : MvPolynomial (Fin D.numBaseVars) k) : D.localizedParameter h ^ D.exponent ∈ D.dilatationCenter h := by
  unfold dilatationCenter
  show (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) D.parameterVariable) ^ D.exponent ∈ _
  rw [← map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

def baseInclusion (h : MvPolynomial (Fin D.numBaseVars) k) : D.BaseChart h →+* D.LocalizedParameterRing h ⧸ D.dilatationCenter h :=
  IsLocalization.Away.lift (Ideal.Quotient.mk D.definingIdeal h)
    (g := Ideal.Quotient.lift D.definingIdeal ((Ideal.Quotient.mk (D.dilatationCenter h)).comp
      ((algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h)).comp (rename Sum.inl).toRingHom))
      (fun i hi => Ideal.Quotient.eq_zero_iff_mem.mpr (D.rename_mem_dilatationIdeal h hi)))
    (by
      rw [Ideal.Quotient.lift_mk]
      exact (IsLocalization.Away.algebraMap_isUnit (S := D.LocalizedParameterRing h) (rename Sum.inl h : D.ParameterPolynomialRing)).map
        (Ideal.Quotient.mk (D.dilatationCenter h)))

lemma baseInclusion_mk (h : MvPolynomial (Fin D.numBaseVars) k) (p : MvPolynomial (Fin D.numBaseVars) k) :
    D.baseInclusion h (algebraMap _ (D.BaseChart h) (Ideal.Quotient.mk D.definingIdeal p)) =
      Ideal.Quotient.mk (D.dilatationCenter h) (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl p)) := by
  unfold baseInclusion
  rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  rfl

lemma mk_const_coordinate (h : MvPolynomial (Fin D.numBaseVars) k) (p : MvPolynomial (Fin D.numBaseVars) k) :
    Ideal.Quotient.mk (D.centerIdeal h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (C (D.baseMap p))) =
      Ideal.Quotient.mk (D.centerIdeal h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (D.baseChange (rename Sum.inl p))) := by
  symm
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_map_of_mem _ (D.baseChange_rename_sub_mem_kernelIdeal p)

def fiberInclusion (h : MvPolynomial (Fin D.numBaseVars) k) : D.FiberChart h →+* D.BaseLocalization h ⧸ D.centerIdeal h :=
  IsLocalization.Away.lift (D.coordinateQuotientHom (Ideal.Quotient.mk D.definingIdeal h))
    (g := (Ideal.Quotient.mk (D.centerIdeal h)).comp ((algebraMap D.BasePolynomialRing (D.BaseLocalization h)).comp C))
    (by
      rw [RingHom.comp_apply, RingHom.comp_apply, coordinateQuotientHom_mk, mk_const_coordinate]
      exact (IsLocalization.Away.algebraMap_isUnit (S := D.BaseLocalization h) (D.baseChange (D.localizingPolynomial h))).map
        (Ideal.Quotient.mk (D.centerIdeal h)))

lemma fiberInclusion_algebraMap (h : MvPolynomial (Fin D.numBaseVars) k) (z : F) :
    D.fiberInclusion h (algebraMap F (D.FiberChart h) z) = Ideal.Quotient.mk (D.centerIdeal h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (C z)) := by
  unfold fiberInclusion
  rw [IsLocalization.Away.lift_eq]
  rfl

lemma baseToFiber_mk (h : MvPolynomial (Fin D.numBaseVars) k) (p : MvPolynomial (Fin D.numBaseVars) k) :
    D.baseToFiber h (algebraMap _ (D.BaseChart h) (Ideal.Quotient.mk D.definingIdeal p)) = algebraMap F (D.FiberChart h) (D.baseMap p) := by
  unfold baseToFiber
  exact Desingularization.FunctorialResolution.DilatationSmoothness.awayMap_algebraMap _ _ _

lemma quotientMap_comp_baseInclusion (h : MvPolynomial (Fin D.numBaseVars) k) : (D.quotientMap h).comp (D.baseInclusion h) = (D.fiberInclusion h).comp (D.baseToFiber h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk D.definingIdeal h))
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, baseInclusion_mk, baseToFiber_mk, fiberInclusion_algebraMap]
  show Ideal.Quotient.mk (D.centerIdeal h) (D.toBaseLocalization h (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl p))) = _
  rw [toBaseLocalization_algebraMap, mk_const_coordinate]

lemma ambientMap_smooth (hF : (algebraMap k F).Smooth) (h : MvPolynomial (Fin D.numBaseVars) k) : (D.toBaseLocalization h).Smooth := by
  have hmap : D.baseChange.Smooth := by
    letI : Algebra (MvPolynomial (Fin D.numBaseVars ⊕ Unit) k) (MvPolynomial (Fin D.numBaseVars ⊕ Unit) F) :=
      MvPolynomial.algebraMvPolynomial
    exact RingHom.Smooth.isStableUnderBaseChange k F (MvPolynomial (Fin D.numBaseVars ⊕ Unit) k)
      (MvPolynomial (Fin D.numBaseVars ⊕ Unit) F) hF
  exact RingHom.Smooth.propertyIsLocal.localizationAwayPreserves D.baseChange (D.localizingPolynomial h) _ _ hmap

lemma fiberLift_coordinate (h : MvPolynomial (Fin D.numBaseVars) k) {Cr : Type u} [CommRing Cr] [Algebra (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) Cr]
    (G1 : D.FiberChart h →+* Cr) (hG1 : G1.comp (D.baseToFiber h) = (algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) Cr).comp (D.baseInclusion h))
    (p : MvPolynomial (Fin D.numBaseVars) k) :
    G1 (algebraMap F (D.FiberChart h) (D.baseMap p)) = algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) Cr
      (Ideal.Quotient.mk (D.dilatationCenter h) (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl p))) := by
  rw [← baseToFiber_mk, ← RingHom.comp_apply G1, hG1, RingHom.comp_apply, baseInclusion_mk]

set_option maxHeartbeats 1000000 in
theorem quotientMap_formallySmooth (h : MvPolynomial (Fin D.numBaseVars) k) (hc1 : (D.baseToFiber h).Smooth) :
    (D.quotientMap h).FormallySmooth := by
  letI : Algebra (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) (D.BaseLocalization h ⧸ D.centerIdeal h) :=
    (D.quotientMap h).toAlgebra
  letI : Algebra (D.BaseChart h) (D.FiberChart h) := (D.baseToFiber h).toAlgebra
  haveI : Algebra.FormallySmooth (D.BaseChart h) (D.FiberChart h) := hc1.formallySmooth
  show Algebra.FormallySmooth (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) (D.BaseLocalization h ⧸ D.centerIdeal h)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ J hJ g => ?_
  letI : Algebra (D.BaseChart h) B :=
    ((algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B).comp (D.baseInclusion h)).toAlgebra
  have hg_base : ∀ b : D.BaseChart h, (g.toRingHom.comp (D.fiberInclusion h)) (algebraMap (D.BaseChart h) (D.FiberChart h) b) =
      algebraMap (D.BaseChart h) (B ⧸ J) b := by
    intro b
    have e1 := DFunLike.congr_fun (D.quotientMap_comp_baseInclusion h) b
    simp only [RingHom.comp_apply] at e1
    show g (D.fiberInclusion h (D.baseToFiber h b)) =
      Ideal.Quotient.mk J (algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B (D.baseInclusion h b))
    rw [← e1]
    exact g.commutes (D.baseInclusion h b)
  let g' : D.FiberChart h →ₐ[D.BaseChart h] B ⧸ J := { g.toRingHom.comp (D.fiberInclusion h) with commutes' := hg_base }
  obtain ⟨G1', hG1'⟩ := Algebra.FormallySmooth.comp_surjective (D.BaseChart h) (D.FiberChart h) J hJ g'
  let G1 : D.FiberChart h →+* B := G1'.toRingHom
  have hG1 : G1.comp (D.baseToFiber h) =
      (algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B).comp (D.baseInclusion h) :=
    RingHom.ext fun b => G1'.commutes b
  have hG1q : ∀ z, Ideal.Quotient.mk J (G1 z) = g (D.fiberInclusion h z) := fun z => DFunLike.congr_fun hG1' z
  let tB : B := algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B
    (Ideal.Quotient.mk (D.dilatationCenter h) (D.localizedParameter h))
  let Φ0 : D.BasePolynomialRing →+* B := eval₂Hom (G1.comp (algebraMap F (D.FiberChart h)))
    (Sum.elim (fun l => G1 (algebraMap F (D.FiberChart h) (D.baseMap (X l)))) (fun _ => tB))
  have hΦ0 : Φ0.comp D.baseChange = ((algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B).comp
      (Ideal.Quotient.mk (D.dilatationCenter h))).comp (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have e := D.fiberLift_coordinate h G1 hG1 (C a)
      rw [show D.baseMap (C a) = algebraMap k F a from D.baseMap.commutes a, rename_C] at e
      simp only [RingHom.comp_apply, baseChange_C, Φ0, eval₂Hom_C]
      exact e
    · rintro (l | u)
      · have e := D.fiberLift_coordinate h G1 hG1 (X l)
        simp only [rename_X] at e
        simp only [RingHom.comp_apply, Φ0, baseChange, map_X, eval₂Hom_X', Sum.elim_inl]
        exact e
      · simp only [RingHom.comp_apply, Φ0, baseChange, map_X, eval₂Hom_X', Sum.elim_inr]
        rfl
  have hunit : IsUnit (Φ0 (D.baseChange (D.localizingPolynomial h))) := by
    rw [← RingHom.comp_apply Φ0, hΦ0]
    simp only [RingHom.comp_apply]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := D.LocalizedParameterRing h)
      (D.localizingPolynomial h)).map (Ideal.Quotient.mk _)).map _
  let Φ1 : D.BaseLocalization h →+* B := IsLocalization.Away.lift (D.baseChange (D.localizingPolynomial h)) hunit
  have hΦ1 : ∀ z, Φ1 (algebraMap D.BasePolynomialRing (D.BaseLocalization h) z) = Φ0 z :=
    IsLocalization.Away.lift_eq _ hunit
  have hker : D.centerIdeal h ≤ RingHom.ker Φ1 := by
    unfold centerIdeal
    rw [Ideal.map_le_iff_le_comap]
    unfold kernelIdeal
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, hΦ1]
      simp only [Φ0, map_sub, eval₂Hom_X', Sum.elim_inl, eval₂Hom_C, RingHom.comp_apply, sub_self]
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, hΦ1]
      simp only [Φ0, map_pow, eval₂Hom_X', Sum.elim_inr]
      show (algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B
        (Ideal.Quotient.mk (D.dilatationCenter h) (D.localizedParameter h))) ^ D.exponent = 0
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (D.parameter_pow_mem_dilatationIdeal h), map_zero]
  let L : D.BaseLocalization h ⧸ D.centerIdeal h →+* B := Ideal.Quotient.lift (D.centerIdeal h) Φ1 (fun a ha => RingHom.mem_ker.mp (hker ha))
  have hLmk : ∀ z, L (Ideal.Quotient.mk (D.centerIdeal h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) z)) = Φ0 z :=
    fun z => hΦ1 z
  have hL_alg : L.comp (D.quotientMap h) = algebraMap (D.LocalizedParameterRing h ⧸ D.dilatationCenter h) B := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (D.localizingPolynomial h))
    rw [← hΦ0]
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply]
    show L (Ideal.Quotient.mk _ (D.toBaseLocalization h (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) p))) = _
    rw [toBaseLocalization_algebraMap]
    exact hΦ1 _
  have hL_lift : (Ideal.Quotient.mk J).comp L = g.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (D.baseChange (D.localizingPolynomial h)))
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, hLmk]
      simp only [Φ0, eval₂Hom_C, RingHom.comp_apply]
      rw [hG1q, fiberInclusion_algebraMap]
      rfl
    · rintro (l | u)
      · simp only [RingHom.comp_apply, hLmk]
        simp only [Φ0, eval₂Hom_X', Sum.elim_inl]
        rw [hG1q, fiberInclusion_algebraMap, mk_const_coordinate]
        simp only [baseChange, rename_X, map_X]
        rfl
      · simp only [RingHom.comp_apply, hLmk]
        simp only [Φ0, eval₂Hom_X', Sum.elim_inr]
        have e := g.commutes (Ideal.Quotient.mk (D.dilatationCenter h) (D.localizedParameter h))
        show Ideal.Quotient.mk J tB = g (Ideal.Quotient.mk (D.centerIdeal h) (algebraMap D.BasePolynomialRing (D.BaseLocalization h) (X (Sum.inr ()))))
        rw [← toBaseLocalization_localizedParameter]
        exact e.symm
  refine ⟨{ toRingHom := L, commutes' := fun a => DFunLike.congr_fun hL_alg a }, ?_⟩
  exact AlgHom.ext fun x => DFunLike.congr_fun hL_lift x

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
