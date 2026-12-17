import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.Generators
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

lemma awayMap_algebraMap {R P : Type*} [CommRing R] [CommRing P] (f : R →+* P) (r : R) (a : R) :
    Localization.awayMap f r (algebraMap R _ a) = algebraMap P (Localization.Away (f r)) (f a) := by
  first
    | exact IsLocalization.map_eq _ _
    | simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

lemma awayMap_invSelf {R P : Type*} [CommRing R] [CommRing P] (f : R →+* P) (r : R) :
    Localization.awayMap f r (IsLocalization.Away.invSelf r) = IsLocalization.Away.invSelf (f r) := by
  have h1 := congrArg (Localization.awayMap f r)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away r) r)
  rw [map_mul, map_one, awayMap_algebraMap] at h1
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f r)) (f r)).mul_left_cancel
    (h1.trans (IsLocalization.Away.mul_invSelf (S := Localization.Away (f r)) (f r)).symm)

structure DilatationData (k F : Type u) [Field k] [CommRing F] [Algebra k F] where
  numBaseVars : ℕ
  numFiberVars : ℕ
  exponent : ℕ
  baseMap : MvPolynomial (Fin numBaseVars) k →ₐ[k] F
  definingIdeal : Ideal (MvPolynomial (Fin numBaseVars) k)
  baseMap_eq_zero_of_mem : ∀ a ∈ definingIdeal, baseMap a = 0

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

abbrev ParameterPolynomialRing : Type u := MvPolynomial (Fin D.numBaseVars ⊕ Unit) k

abbrev parameterVariable : D.ParameterPolynomialRing := X (Sum.inr ())

abbrev TargetPolynomialRing : Type u := MvPolynomial (Option (Fin D.numBaseVars ⊕ Fin D.numFiberVars)) F

def parameterSubstitution : D.ParameterPolynomialRing →ₐ[k] D.TargetPolynomialRing :=
  aeval (Sum.elim (fun l => C (D.baseMap (X l)) + X none ^ D.exponent * X (some (Sum.inl l))) (fun _ => X none))

abbrev LocalizedParameterRing (h : MvPolynomial (Fin D.numBaseVars) k) : Type u := Localization.Away (rename Sum.inl h : D.ParameterPolynomialRing)

def dilatationCenter (h : MvPolynomial (Fin D.numBaseVars) k) : Ideal (D.LocalizedParameterRing h) :=
  Ideal.map (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h)) (Ideal.map (rename Sum.inl) D.definingIdeal ⊔ Ideal.span {D.parameterVariable ^ D.exponent})

abbrev chartDilatation (h : MvPolynomial (Fin D.numBaseVars) k) := dilatation (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) D.parameterVariable) (D.dilatationCenter h) D.exponent

abbrev BasePolynomialRing : Type u := MvPolynomial (Fin D.numBaseVars ⊕ Unit) F

def baseChange : D.ParameterPolynomialRing →+* D.BasePolynomialRing := MvPolynomial.map (algebraMap k F)

abbrev localizingPolynomial (h : MvPolynomial (Fin D.numBaseVars) k) : D.ParameterPolynomialRing := rename Sum.inl h

abbrev BaseLocalization (h : MvPolynomial (Fin D.numBaseVars) k) : Type u := Localization.Away (D.baseChange (D.localizingPolynomial h))

def toBaseLocalization (h : MvPolynomial (Fin D.numBaseVars) k) : D.LocalizedParameterRing h →+* D.BaseLocalization h := Localization.awayMap D.baseChange (D.localizingPolynomial h)

abbrev localizedParameter (h : MvPolynomial (Fin D.numBaseVars) k) : D.LocalizedParameterRing h := algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) D.parameterVariable

def kernelIdeal : Ideal D.BasePolynomialRing :=
  Ideal.span (Set.range fun l : Fin D.numBaseVars => (X (Sum.inl l) - C (D.baseMap (X l)) : D.BasePolynomialRing)) ⊔
    Ideal.span {(X (Sum.inr ()) : D.BasePolynomialRing) ^ D.exponent}

def centerIdeal (h : MvPolynomial (Fin D.numBaseVars) k) : Ideal (D.BaseLocalization h) := Ideal.map (algebraMap D.BasePolynomialRing (D.BaseLocalization h)) D.kernelIdeal

lemma toBaseLocalization_algebraMap (h : MvPolynomial (Fin D.numBaseVars) k) (p : D.ParameterPolynomialRing) :
    D.toBaseLocalization h (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) p) = algebraMap D.BasePolynomialRing (D.BaseLocalization h) (D.baseChange p) := by
  exact awayMap_algebraMap D.baseChange (D.localizingPolynomial h) p

lemma baseChange_X (v : Fin D.numBaseVars ⊕ Unit) : D.baseChange (X v) = X v := by
  simp [baseChange]

lemma baseChange_C (a : k) : D.baseChange (C a) = C (algebraMap k F a) := by
  simp [baseChange]

lemma baseChange_rename_sub_mem_kernelIdeal (p : MvPolynomial (Fin D.numBaseVars) k) :
    D.baseChange (rename Sum.inl p) - C (D.baseMap p) ∈ D.kernelIdeal := by
  rw [← Ideal.Quotient.eq]
  have key : (Ideal.Quotient.mk D.kernelIdeal).comp (D.baseChange.comp (rename Sum.inl).toRingHom) =
      (Ideal.Quotient.mk D.kernelIdeal).comp ((C : F →+* D.BasePolynomialRing).comp D.baseMap.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have hc : D.baseMap (C a) = algebraMap k F a := by
        have := D.baseMap.commutes a
        rwa [MvPolynomial.algebraMap_eq] at this
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C,
        D.baseChange_C, hc]
    · intro l
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X]
      rw [Ideal.Quotient.eq, D.baseChange_X]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩)
  exact RingHom.congr_fun key p

lemma baseChange_rename_mem_kernelIdeal {i : MvPolynomial (Fin D.numBaseVars) k} (hi : i ∈ D.definingIdeal) : D.baseChange (rename Sum.inl i) ∈ D.kernelIdeal := by
  have h6 := D.baseChange_rename_sub_mem_kernelIdeal i
  rwa [D.baseMap_eq_zero_of_mem i hi, map_zero, sub_zero] at h6

lemma baseChange_parameter_pow : D.baseChange (D.parameterVariable ^ D.exponent) = (X (Sum.inr ()) : D.BasePolynomialRing) ^ D.exponent := by
  first
    | (rw [map_pow, D.baseChange_X])
    | simp [baseChange]

lemma dilatationCenter_le_comap (h : MvPolynomial (Fin D.numBaseVars) k) : D.dilatationCenter h ≤ (D.centerIdeal h).comap (D.toBaseLocalization h) := by
  intro x hx
  unfold dilatationCenter at hx
  refine (Ideal.map_le_iff_le_comap.mpr ?_) hx
  refine sup_le ?_ ?_
  · refine Ideal.map_le_iff_le_comap.mpr ?_
    intro i hi
    simp only [Ideal.mem_comap]
    rw [D.toBaseLocalization_algebraMap]
    exact Ideal.mem_map_of_mem _ (D.baseChange_rename_mem_kernelIdeal hi)
  · rw [Ideal.span_le]
    rintro _ rfl
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [D.toBaseLocalization_algebraMap, D.baseChange_parameter_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

abbrev dilatedSubring (h : MvPolynomial (Fin D.numBaseVars) k) := dilatation (D.toBaseLocalization h (D.localizedParameter h)) (D.centerIdeal h) D.exponent

lemma awayMap_mem_dilatedSubring (h : MvPolynomial (Fin D.numBaseVars) k) (x : D.chartDilatation h) :
    Localization.awayMap (D.toBaseLocalization h) (D.localizedParameter h) x.1 ∈ D.dilatedSubring h := by
  let S : Subring (Localization.Away (D.localizedParameter h)) :=
    (D.dilatedSubring h).toSubring.comap
      (Localization.awayMap (D.toBaseLocalization h) (D.localizedParameter h))
  have hmem : x.1 ∈ S := by
    refine dilatation_le_of_generators (D.localizedParameter h) D.exponent (D.dilatationCenter h) S ?_ ?_ x.2
    · intro a
      show Localization.awayMap (D.toBaseLocalization h) (D.localizedParameter h)
        (algebraMap _ _ a) ∈ D.dilatedSubring h
      rw [awayMap_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
    · intro w hw
      show Localization.awayMap (D.toBaseLocalization h) (D.localizedParameter h)
        (algebraMap _ _ w * IsLocalization.Away.invSelf (D.localizedParameter h) ^ D.exponent) ∈ D.dilatedSubring h
      rw [map_mul, map_pow, awayMap_algebraMap, awayMap_invSelf]
      exact generator_mem_dilatation _ _ _ (D.dilatationCenter_le_comap h hw)
  exact hmem

def dilatationToDilatedSubring (h : MvPolynomial (Fin D.numBaseVars) k) : D.chartDilatation h →+* D.dilatedSubring h :=
  ((Localization.awayMap (D.toBaseLocalization h) (D.localizedParameter h)).comp (D.chartDilatation h).val.toRingHom).codRestrict _
    (fun x => D.awayMap_mem_dilatedSubring h x)

lemma dilatationToDilatedSubring_algebraMap (h : MvPolynomial (Fin D.numBaseVars) k) (a : D.LocalizedParameterRing h) :
    D.dilatationToDilatedSubring h (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) a) = algebraMap (D.BaseLocalization h) (D.dilatedSubring h) (D.toBaseLocalization h a) := by
  exact Subtype.ext (awayMap_algebraMap (D.toBaseLocalization h) (D.localizedParameter h) a)

abbrev TargetLocalization (h : MvPolynomial (Fin D.numBaseVars) k) : Type u := Localization.Away (D.parameterSubstitution (D.localizingPolynomial h))

def basePolynomialToTarget : D.BasePolynomialRing →+* D.TargetPolynomialRing :=
  eval₂Hom C (Sum.elim (fun l => C (D.baseMap (X l)) + X none ^ D.exponent * X (some (Sum.inl l))) (fun _ => X none))

lemma basePolynomialToTarget_baseChange (p : D.ParameterPolynomialRing) : D.basePolynomialToTarget (D.baseChange p) = D.parameterSubstitution p := by
  have key : D.basePolynomialToTarget.comp D.baseChange =
      (D.parameterSubstitution : D.ParameterPolynomialRing →+* D.TargetPolynomialRing) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [basePolynomialToTarget, baseChange, parameterSubstitution, MvPolynomial.algebraMap_apply]
    · intro v
      simp [basePolynomialToTarget, baseChange, parameterSubstitution]
  exact RingHom.congr_fun key p

lemma basePolynomialToTarget_parameter : D.basePolynomialToTarget (X (Sum.inr ())) = X none := by
  simp [basePolynomialToTarget]

lemma basePolynomialToTarget_generator (l : Fin D.numBaseVars) :
    D.basePolynomialToTarget (X (Sum.inl l) - C (D.baseMap (X l))) = X none ^ D.exponent * X (some (Sum.inl l)) := by
  simp only [basePolynomialToTarget, map_sub, eval₂Hom_X', eval₂Hom_C, Sum.elim_inl]
  ring

lemma isUnit_parameterSubstitution_localizingPolynomial (h : MvPolynomial (Fin D.numBaseVars) k) :
    IsUnit (algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (D.parameterSubstitution (D.localizingPolynomial h))) := by
  exact IsLocalization.Away.algebraMap_isUnit _

def baseToTarget (h : MvPolynomial (Fin D.numBaseVars) k) : D.BaseLocalization h →+* D.TargetLocalization h :=
  IsLocalization.Away.lift (D.baseChange (D.localizingPolynomial h)) (g := (algebraMap D.TargetPolynomialRing (D.TargetLocalization h)).comp D.basePolynomialToTarget)
    (by rw [RingHom.comp_apply, D.basePolynomialToTarget_baseChange (D.localizingPolynomial h)]; exact D.isUnit_parameterSubstitution_localizingPolynomial h)

lemma baseToTarget_algebraMap (h : MvPolynomial (Fin D.numBaseVars) k) (z : D.BasePolynomialRing) :
    D.baseToTarget h (algebraMap D.BasePolynomialRing (D.BaseLocalization h) z) = algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (D.basePolynomialToTarget z) := by
  unfold baseToTarget
  first
    | exact IsLocalization.Away.lift_eq _ _ _
    | exact IsLocalization.lift_eq _ _

lemma toBaseLocalization_localizedParameter (h : MvPolynomial (Fin D.numBaseVars) k) :
    D.toBaseLocalization h (D.localizedParameter h) = algebraMap D.BasePolynomialRing (D.BaseLocalization h) (X (Sum.inr ())) := by
  show D.toBaseLocalization h (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h)
    (X (Sum.inr ()))) = _
  rw [D.toBaseLocalization_algebraMap, D.baseChange_X]

lemma baseToTarget_localizedParameter (h : MvPolynomial (Fin D.numBaseVars) k) :
    D.baseToTarget h (D.toBaseLocalization h (D.localizedParameter h)) = algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (X none) := by
  rw [D.toBaseLocalization_localizedParameter, D.baseToTarget_algebraMap,
    D.basePolynomialToTarget_parameter]

lemma parameter_mem_nonZeroDivisors_target (h : MvPolynomial (Fin D.numBaseVars) k) :
    algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (X none) ∈ nonZeroDivisors (D.TargetLocalization h) := by
  exact algebraMap_mem_nonZeroDivisors_of_isLocalization
    (Submonoid.powers (D.parameterSubstitution (D.localizingPolynomial h)))
    (MvPolynomial.isRegular_X.mem_nonZeroDivisors)

lemma baseToTarget_centerIdeal (h : MvPolynomial (Fin D.numBaseVars) k) :
    ∀ w ∈ D.centerIdeal h, D.baseToTarget h w ∈ Ideal.span {D.baseToTarget h (D.toBaseLocalization h (D.localizedParameter h)) ^ D.exponent} := by
  rw [D.baseToTarget_localizedParameter h]
  intro w hw
  have hle : D.kernelIdeal ≤ (Ideal.span {(algebraMap D.TargetPolynomialRing (D.TargetLocalization h)
      (X none) ^ D.exponent)}).comap
      ((D.baseToTarget h).comp (algebraMap D.BasePolynomialRing (D.BaseLocalization h))) := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply]
      rw [D.baseToTarget_algebraMap, D.basePolynomialToTarget_generator, map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le]
      rintro _ rfl
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply]
      rw [D.baseToTarget_algebraMap, map_pow, D.basePolynomialToTarget_parameter, map_pow]
      exact Ideal.mem_span_singleton_self _
  have hmap : D.centerIdeal h ≤ (Ideal.span {(algebraMap D.TargetPolynomialRing (D.TargetLocalization h)
      (X none) ^ D.exponent)}).comap (D.baseToTarget h) := by
    unfold centerIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
    exact hle
  exact hmap hw

lemma exists_dilatedToTarget (h : MvPolynomial (Fin D.numBaseVars) k) :
    ∃ v : D.dilatedSubring h →+* D.TargetLocalization h, v.comp (algebraMap (D.BaseLocalization h) (D.dilatedSubring h)) = D.baseToTarget h := by
  have hT : D.baseToTarget h (D.toBaseLocalization h (D.localizedParameter h)) ∈
      nonZeroDivisors (D.TargetLocalization h) := by
    rw [D.baseToTarget_localizedParameter]
    exact D.parameter_mem_nonZeroDivisors_target h
  exact ((dilatationUniversalProperty.{u} _ _ _ _ _ (D.baseToTarget h) hT).1).mpr
    (D.baseToTarget_centerIdeal h)

def dilatedToTarget (h : MvPolynomial (Fin D.numBaseVars) k) : D.dilatedSubring h →+* D.TargetLocalization h := (D.exists_dilatedToTarget h).choose

lemma dilatedToTarget_algebraMap (h : MvPolynomial (Fin D.numBaseVars) k) (a : D.BaseLocalization h) :
    D.dilatedToTarget h (algebraMap (D.BaseLocalization h) (D.dilatedSubring h) a) = D.baseToTarget h a := by
  exact RingHom.congr_fun (D.exists_dilatedToTarget h).choose_spec a

def polynomialToTarget (h : MvPolynomial (Fin D.numBaseVars) k) : MvPolynomial (Fin D.numFiberVars) (D.dilatedSubring h) →+* D.TargetLocalization h :=
  eval₂Hom (D.dilatedToTarget h) (fun j => algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (X (some (Sum.inr j))))

def chartMap (h : MvPolynomial (Fin D.numBaseVars) k) : MvPolynomial (Fin D.numFiberVars) (D.chartDilatation h) →+* D.TargetLocalization h :=
  (D.polynomialToTarget h).comp (MvPolynomial.map (D.dilatationToDilatedSubring h))

lemma chartMap_C (h : MvPolynomial (Fin D.numBaseVars) k) (p : D.ParameterPolynomialRing) :
    D.chartMap h (C (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) p))) =
      algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (D.parameterSubstitution p) := by
  simp only [chartMap, polynomialToTarget, RingHom.comp_apply, map_C, eval₂Hom_C]
  rw [D.dilatationToDilatedSubring_algebraMap, D.dilatedToTarget_algebraMap,
    D.toBaseLocalization_algebraMap, D.baseToTarget_algebraMap, D.basePolynomialToTarget_baseChange]

lemma chartMap_X (h : MvPolynomial (Fin D.numBaseVars) k) (j : Fin D.numFiberVars) :
    D.chartMap h (X j) = algebraMap D.TargetPolynomialRing (D.TargetLocalization h) (X (some (Sum.inr j))) := by
  simp [chartMap, polynomialToTarget]

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
