import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.CoactionOnCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)
  (h : MvPolynomial (Fin S.L) k) {wh : CharacterLattice S.jetData.rank}
  (hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h))

theorem algebraMap_chart_eq_C (c : k) : algebraMap k (S.DilatationPolynomialRing h) c =
    MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.C c))) := by
  rfl

theorem coactionChart_algebraMap (c : k) :
    coactionChart S hρ h hwh (algebraMap k (S.DilatationPolynomialRing h) c) = single 0 (algebraMap k (S.DilatationPolynomialRing h) c) := by
  have hC : coactionPoly S hρ (MvPolynomial.C c) = single 0 (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  rw [algebraMap_chart_eq_C, coactionChart_C_algebraMap, hC, mapRingHom_single]
  rfl

theorem counit_coactionPoly (p : S.ParameterPolynomialRing) : _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit _ (coactionPoly S hρ p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply k S.ParameterPolynomialRing, AlgHom.commutes]
    rfl
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    rcases i with i | i
    · simp only [coactionPoly, MvPolynomial.aeval_X, Sum.elim_inl, counit_single]
    · simp only [coactionPoly, MvPolynomial.aeval_X, Sum.elim_inr, counit_single]

theorem counit_coactionAway (z : S.LocalizedParameterRing h) : _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit _ (coactionAway S hρ h hwh z) = z := by
  have H : (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit (R := S.LocalizedParameterRing h) (S.jetData.rank + 2)).toRingHom.comp
      (coactionAway S hρ h hwh) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) ?_
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coactionAway_algebraMap]
    rw [← map_counit, counit_coactionPoly]
  exact RingHom.congr_fun H z

theorem counit_coactionLocalization (z : LocalizationAtT S h) : _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit _ (coactionLocalization S hρ h hwh z) = z := by
  have H : (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit (R := LocalizationAtT S h) (S.jetData.rank + 2)).toRingHom.comp
      (coactionLocalization S hρ h hwh) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ?_
    refine RingHom.ext fun w => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coactionLocalization_algebraMap]
    rw [← map_counit, counit_coactionAway]
  exact RingHom.congr_fun H z

theorem counit_coactionBase (z : S.chartDilatation h) : _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit _ (coactionBase S hρ h hwh z) = z := by
  apply Subtype.ext
  have key := map_counit (algebraMap (S.chartDilatation h) (LocalizationAtT S h)) (coactionBase S hρ h hwh z)
  rw [map_coactionBase, counit_coactionLocalization] at key
  exact key

theorem counit_coactionChart (f : S.DilatationPolynomialRing h) : _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit _ (coactionChart S hρ h hwh f) = f := by
  have H : (_root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.counit (R := S.DilatationPolynomialRing h) (S.jetData.rank + 2)).toRingHom.comp
      (coactionChart S hρ h hwh) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coactionChart_C]
      rw [← map_counit, counit_coactionBase]
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coactionChart_X, counit_single]
  exact RingHom.congr_fun H f

def torusAction {Λ : Type u} [CommRing Λ] [Algebra k Λ] (s : Fin (S.jetData.rank + 2) → Λˣ) (y : S.DilatationPolynomialRing h →ₐ[k] Λ) :
    S.DilatationPolynomialRing h →ₐ[k] Λ :=
  { ((evalUnits s : AddMonoidAlgebra Λ (CharacterLattice S.jetData.rank) →ₐ[Λ] Λ).toRingHom.comp
      ((mapRingHom _ (y : S.DilatationPolynomialRing h →+* Λ)).comp (coactionChart S hρ h hwh))) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        RingHom.coe_comp, Function.comp_apply, coactionChart_algebraMap, mapRingHom_single, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, evalUnits_single, AlgHom.commutes]
      simp }

theorem torusAction_apply {Λ : Type u} [CommRing Λ] [Algebra k Λ] (s : Fin (S.jetData.rank + 2) → Λˣ) (y : S.DilatationPolynomialRing h →ₐ[k] Λ)
    (f : S.DilatationPolynomialRing h) : torusAction S hρ h hwh s y f = evalUnits s (mapRingHom _ (y : S.DilatationPolynomialRing h →+* Λ) (coactionChart S hρ h hwh f)) := rfl

private theorem prod_units_pow_piSingle {Λ : Type*} [CommRing Λ] {n : ℕ} (s : Fin n → Λˣ) (i : Fin n) (e : ℤ) :
    (∏ a, s a ^ (Pi.single i e : Fin n → ℤ) a) = s i ^ e := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem torusAction_T {Λ : Type u} [CommRing Λ] [Algebra k Λ] (s : Fin (S.jetData.rank + 2) → Λˣ) (y : S.DilatationPolynomialRing h →ₐ[k] Λ) :
    torusAction S hρ h hwh s y (S.chartParameter h) = (s (Fin.natAdd S.jetData.rank 0) : Λ) * y (S.chartParameter h) := by
  rw [torusAction_apply, coactionChart_T, mapRingHom_single, evalUnits_single, mul_comm]
  simp only [weightT, prod_units_pow_piSingle, zpow_one]
  rfl

theorem torusAction_C_X_inl {Λ : Type u} [CommRing Λ] [Algebra k Λ] (s : Fin (S.jetData.rank + 2) → Λˣ) (y : S.DilatationPolynomialRing h →ₐ[k] Λ) (i : Fin S.L) :
    torusAction S hρ h hwh s y (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)
      (MvPolynomial.X (Sum.inl i))))) =
      ((∏ a, s a ^ coordWeight S hρ i a : Λˣ) : Λ) * y (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.X (Sum.inl i))))) := by
  rw [torusAction_apply, coactionChart_C_X_inl, mapRingHom_single, evalUnits_single, mul_comm]
  rfl

theorem torusAction_X {Λ : Type u} [CommRing Λ] [Algebra k Λ] (s : Fin (S.jetData.rank + 2) → Λˣ) (y : S.DilatationPolynomialRing h →ₐ[k] Λ) (j : Fin S.jetData.rank) :
    torusAction S hρ h hwh s y (MvPolynomial.X j) = (((s (Fin.castAdd 2 j))⁻¹ : Λˣ) : Λ) * y (MvPolynomial.X j) := by
  rw [torusAction_apply, coactionChart_X, mapRingHom_single, evalUnits_single, mul_comm]
  simp only [weightVar, prod_units_pow_piSingle, zpow_neg, zpow_one]
  rfl

theorem map_torusAction {Λ Λ' : Type u} [CommRing Λ] [Algebra k Λ] [CommRing Λ'] [Algebra k Λ'] (g : Λ →ₐ[k] Λ')
    (s : Fin (S.jetData.rank + 2) → Λˣ) (y : S.DilatationPolynomialRing h →ₐ[k] Λ) (f : S.DilatationPolynomialRing h) :
    g (torusAction S hρ h hwh s y f) = torusAction S hρ h hwh (fun a => Units.map (g : Λ →* Λ') (s a)) (g.comp y) f := by
  rw [torusAction_apply, torusAction_apply]
  refine (map_evalUnits (g : Λ →+* Λ') s _).trans ?_
  rw [AlgHom.comp_toRingHom, mapRingHom_comp]
  rfl

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
