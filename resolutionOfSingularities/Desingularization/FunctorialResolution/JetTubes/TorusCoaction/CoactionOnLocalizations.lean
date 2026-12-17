import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.CoordinateWeights
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings

abbrev weightT (r : ℕ) : CharacterLattice r := Pi.single (Fin.natAdd r 0) 1

abbrev weightVar {r : ℕ} (j : Fin r) : CharacterLattice r := Pi.single (Fin.castAdd 2 j) (-1)

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

def coactionPoly : S.ParameterPolynomialRing →ₐ[k] AddMonoidAlgebra S.ParameterPolynomialRing (CharacterLattice S.jetData.rank) :=
  MvPolynomial.aeval (Sum.elim (fun i => single (coordWeight S hρ i) (MvPolynomial.X (Sum.inl i)))
    (fun _ => single (weightT S.jetData.rank) (MvPolynomial.X (Sum.inr ()))))

private theorem mem_coefficientIdeal_iff {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] (I : Ideal R) (F : AddMonoidAlgebra R M) :
    F ∈ coefficientIdeal I ↔ ∀ m, F.coeff m ∈ I :=
  Iff.rfl

private theorem coefficientIdeal_mono {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] {I J : Ideal R} (hIJ : I ≤ J)
    {F : AddMonoidAlgebra R M} (hF : F ∈ coefficientIdeal I) : F ∈ coefficientIdeal J :=
  fun m => hIJ (hF m)

private theorem single_mem_coefficientIdeal {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] {I : Ideal R} (m : M) {x : R}
    (hx : x ∈ I) : single m x ∈ coefficientIdeal I := by
  classical
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hx
  · exact I.zero_mem

private theorem mapRingHom_mem_coefficientIdeal {R R' : Type*} [CommRing R] [CommRing R'] {M : Type*} [AddCommMonoid M]
    (f : R →+* R') {I : Ideal R} {J : Ideal R'} (hIJ : I.map f ≤ J) {F : AddMonoidAlgebra R M}
    (hF : F ∈ coefficientIdeal I) : mapRingHom M f F ∈ coefficientIdeal J := by
  intro n
  rw [coeff_mapRingHom]
  exact hIJ (Ideal.mem_map_of_mem f (hF n))

theorem coactionPoly_T : coactionPoly S hρ S.parameterVariable = single (weightT S.jetData.rank) S.parameterVariable := by
  simp [coactionPoly]

theorem coactionPoly_X_inl (i : Fin S.L) : coactionPoly S hρ (MvPolynomial.X (Sum.inl i)) = single (coordWeight S hρ i) (MvPolynomial.X (Sum.inl i)) := by
  simp [coactionPoly]

theorem coactionPoly_rename (p : MvPolynomial (Fin S.L) k) :
    coactionPoly S hρ (MvPolynomial.rename Sum.inl p) = mapRingHom _ (MvPolynomial.rename Sum.inl).toRingHom (coactionBasePoly S hρ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [coactionPoly, coactionBasePoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.rename_X, coactionPoly_X_inl]
    simp [coactionBasePoly, mapRingHom_single]

theorem coactionPoly_rename_mem_coefficientIdeal (p : MvPolynomial (Fin S.L) k) (hp : p ∈ S.quotientIdealI) :
    coactionPoly S hρ (MvPolynomial.rename Sum.inl p) ∈ coefficientIdeal (Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI) := by
  rw [coactionPoly_rename]
  exact mapRingHom_mem_coefficientIdeal _ (le_refl _) (coactionBasePoly_mem_coefficientIdeal S hρ p hp)

variable (h : MvPolynomial (Fin S.L) k) {wh : CharacterLattice S.jetData.rank}
  (hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h))

def coactionAway : S.LocalizedParameterRing h →+* AddMonoidAlgebra (S.LocalizedParameterRing h) (CharacterLattice S.jetData.rank) :=
  IsLocalization.Away.lift (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)
    (g := (mapRingHom _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h))).comp (coactionPoly S hρ).toRingHom)
    (by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hwh, mapRingHom_single]
      exact isUnit_single _ (IsLocalization.Away.algebraMap_isUnit _))

theorem coactionAway_algebraMap (p : S.ParameterPolynomialRing) :
    coactionAway S hρ h hwh (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p) = mapRingHom _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) (coactionPoly S hρ p) := by
  unfold coactionAway
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem coactionAway_mem_coefficientIdeal (w : S.LocalizedParameterRing h) (hw : w ∈ S.dilatationCenter h) : coactionAway S hρ h hwh w ∈ coefficientIdeal (S.dilatationCenter h) := by
  have hT : Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI ⊔ Ideal.span {S.parameterVariable ^ S.M} ≤
      Ideal.comap (coactionPoly S hρ).toRingHom
        (coefficientIdeal (Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI ⊔ Ideal.span {S.parameterVariable ^ S.M})) := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) ((Ideal.span_le).mpr ?_)
    · intro p hp
      exact coefficientIdeal_mono le_sup_left (coactionPoly_rename_mem_coefficientIdeal S hρ p hp)
    · rintro _ rfl
      rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [map_pow, coactionPoly_T, single_pow]
      exact single_mem_coefficientIdeal _ (le_sup_right (a := Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI)
        (Ideal.subset_span rfl))
  have hA : Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI ⊔ Ideal.span {S.parameterVariable ^ S.M} ≤
      Ideal.comap (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h))
        (Ideal.comap (coactionAway S hρ h hwh) (coefficientIdeal (S.dilatationCenter h))) := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap, coactionAway_algebraMap]
    exact mapRingHom_mem_coefficientIdeal _ le_rfl (hT hx)
  exact Ideal.map_le_iff_le_comap.mpr hA hw

abbrev LocalizationAtT : Type u := Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)

def coactionLocalization : LocalizationAtT S h →+* AddMonoidAlgebra (LocalizationAtT S h) (CharacterLattice S.jetData.rank) :=
  IsLocalization.Away.lift (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)
    (g := (mapRingHom _ (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h))).comp (coactionAway S hρ h hwh))
    (by
      rw [RingHom.comp_apply, coactionAway_algebraMap, coactionPoly_T, mapRingHom_single, mapRingHom_single]
      exact isUnit_single _ (IsLocalization.Away.algebraMap_isUnit _))

theorem coactionLocalization_algebraMap (z : S.LocalizedParameterRing h) :
    coactionLocalization S hρ h hwh (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h) z) =
      mapRingHom _ (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h)) (coactionAway S hρ h hwh z) := by
  unfold coactionLocalization
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem coactionLocalization_invSelf : coactionLocalization S hρ h hwh (IsLocalization.Away.invSelf (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) =
    single (-weightT S.jetData.rank) (IsLocalization.Away.invSelf (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) := by
  set t := algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable
  have hu : coactionLocalization S hρ h hwh (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h) t) =
      single (weightT S.jetData.rank) (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h) t) := by
    rw [coactionLocalization_algebraMap, coactionAway_algebraMap, coactionPoly_T, mapRingHom_single, mapRingHom_single]
  have h1 : coactionLocalization S hρ h hwh (IsLocalization.Away.invSelf t) *
      coactionLocalization S hρ h hwh (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h) t) = 1 := by
    rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h2 : coactionLocalization S hρ h hwh (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h) t) *
      single (-weightT S.jetData.rank) (IsLocalization.Away.invSelf t) = 1 := by
    rw [hu, single_mul_single, add_neg_cancel, IsLocalization.Away.mul_invSelf]
    rfl
  exact left_inv_eq_right_inv h1 h2

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
