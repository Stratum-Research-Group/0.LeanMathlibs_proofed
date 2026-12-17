import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.CoactionOnLocalizations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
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

def baseCoeffSubring : Subring (AddMonoidAlgebra (LocalizationAtT S h) (CharacterLattice S.jetData.rank)) where
  carrier := {F | ∀ l, F.coeff l ∈ S.chartDilatation h}
  mul_mem' := by
    classical
    intro F G hF hG l
    rw [coeff_mul]; simp only [Finsupp.sum]
    exact sum_mem fun a _ => sum_mem fun b _ => by
      split_ifs
      · exact mul_mem (hF a) (hG b)
      · exact zero_mem _
  one_mem' := by
    classical
    intro l; rw [one_def, coeff_single, Finsupp.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := fun {F G} hF hG l => by rw [coeff_add, Finsupp.add_apply]; exact add_mem (hF l) (hG l)
  zero_mem' := fun l => by simp only [coeff_zero, Finsupp.zero_apply]; exact zero_mem _
  neg_mem' := fun {F} hF l => by rw [coeff_neg, Finsupp.neg_apply]; exact neg_mem (hF l)

theorem coactionLocalization_mem_baseCoeffSubring (z : LocalizationAtT S h) (hz : z ∈ S.chartDilatation h) : coactionLocalization S hρ h hwh z ∈ baseCoeffSubring S h := by
  change z ∈ Algebra.adjoin _ _ at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    intro l
    rw [map_mul, map_pow, coactionLocalization_algebraMap, coactionLocalization_invSelf, single_pow, coeff_mul_single_apply, coeff_mapRingHom]
    exact Algebra.subset_adjoin ⟨_, coactionAway_mem_coefficientIdeal S hρ h hwh w hw _, rfl⟩
  | algebraMap z =>
    intro l; rw [coactionLocalization_algebraMap, coeff_mapRingHom]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

def coactionBaseFun (z : S.chartDilatation h) : AddMonoidAlgebra (S.chartDilatation h) (CharacterLattice S.jetData.rank) :=
  ofCoeff (Finsupp.ofSupportFinite
    (fun l => (⟨(coactionLocalization S hρ h hwh z).coeff l, coactionLocalization_mem_baseCoeffSubring S hρ h hwh z z.2 l⟩ : S.chartDilatation h))
    ((coactionLocalization S hρ h hwh z).coeff.support.finite_toSet.subset fun l hl => by
      simp only [Function.mem_support, ne_eq] at hl
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0; apply hl; exact Subtype.ext h0))

theorem mapRingHom_algebraMap_base_injective : Function.Injective (mapRingHom (CharacterLattice S.jetData.rank) (algebraMap (S.chartDilatation h) (LocalizationAtT S h))) := by
  intro F G e
  rw [← coeff_inj]; ext l
  have := congrArg (fun F => F.coeff l) e
  simp only [coeff_mapRingHom] at this
  exact this

theorem map_coactionBaseFun (z : S.chartDilatation h) :
    mapRingHom (CharacterLattice S.jetData.rank) (algebraMap (S.chartDilatation h) (LocalizationAtT S h)) (coactionBaseFun S hρ h hwh z) = coactionLocalization S hρ h hwh z := by
  rw [← coeff_inj]; ext l; rw [coeff_mapRingHom]; rfl

def coactionBase : S.chartDilatation h →+* AddMonoidAlgebra (S.chartDilatation h) (CharacterLattice S.jetData.rank) where
  toFun := coactionBaseFun S hρ h hwh
  map_one' := mapRingHom_algebraMap_base_injective S h (by rw [map_coactionBaseFun, map_one]; exact map_one _)
  map_mul' x y := mapRingHom_algebraMap_base_injective S h (by rw [map_coactionBaseFun, map_mul, map_coactionBaseFun, map_coactionBaseFun]; exact map_mul _ _ _)
  map_zero' := mapRingHom_algebraMap_base_injective S h (by rw [map_coactionBaseFun, map_zero]; exact map_zero _)
  map_add' x y := mapRingHom_algebraMap_base_injective S h (by rw [map_coactionBaseFun, map_add, map_coactionBaseFun, map_coactionBaseFun]; exact map_add _ _ _)

theorem map_coactionBase (z : S.chartDilatation h) :
    mapRingHom (CharacterLattice S.jetData.rank) (algebraMap (S.chartDilatation h) (LocalizationAtT S h)) (coactionBase S hρ h hwh z) = coactionLocalization S hρ h hwh z :=
  map_coactionBaseFun S hρ h hwh z

theorem coactionBase_algebraMap (p : S.ParameterPolynomialRing) :
    coactionBase S hρ h hwh (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) =
      mapRingHom _ ((algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)).comp (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h))) (coactionPoly S hρ p) := by
  apply mapRingHom_algebraMap_base_injective S h
  rw [map_coactionBase, ← RingHom.comp_apply (mapRingHom (CharacterLattice S.jetData.rank) (algebraMap (S.chartDilatation h) (LocalizationAtT S h))), ← mapRingHom_comp]
  change coactionLocalization S hρ h hwh (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) = _
  rw [coactionLocalization_algebraMap, coactionAway_algebraMap, ← RingHom.comp_apply (mapRingHom (CharacterLattice S.jetData.rank) (algebraMap (S.LocalizedParameterRing h) (LocalizationAtT S h))),
    ← mapRingHom_comp]
  rfl

def coactionChart : S.DilatationPolynomialRing h →+* AddMonoidAlgebra (S.DilatationPolynomialRing h) (CharacterLattice S.jetData.rank) :=
  MvPolynomial.eval₂Hom ((mapRingHom _ MvPolynomial.C).comp (coactionBase S hρ h hwh))
    (fun j => single (weightVar j) (MvPolynomial.X j))

theorem coactionChart_C (z : S.chartDilatation h) : coactionChart S hρ h hwh (MvPolynomial.C z) = mapRingHom _ MvPolynomial.C (coactionBase S hρ h hwh z) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem coactionChart_X (j : Fin S.jetData.rank) : coactionChart S hρ h hwh (MvPolynomial.X j) = single (weightVar j) (MvPolynomial.X j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem coactionChart_C_algebraMap (p : S.ParameterPolynomialRing) :
    coactionChart S hρ h hwh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      mapRingHom _ (MvPolynomial.C.comp ((algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)).comp (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h))))
        (coactionPoly S hρ p) := by
  rw [coactionChart_C, coactionBase_algebraMap, ← RingHom.comp_apply, ← mapRingHom_comp]

theorem coactionChart_T : coactionChart S hρ h hwh (S.chartParameter h) = single (weightT S.jetData.rank) (S.chartParameter h) := by
  rw [Desingularization.FunctorialResolution.JetTubes.JetSetup.chartParameter, coactionChart_C_algebraMap, coactionPoly_T, mapRingHom_single]; rfl

theorem coactionChart_C_X_inl (i : Fin S.L) :
    coactionChart S hρ h hwh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)
      (MvPolynomial.X (Sum.inl i))))) =
      single (coordWeight S hρ i) (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)
        (MvPolynomial.X (Sum.inl i))))) := by
  rw [coactionChart_C_algebraMap, coactionPoly_X_inl, mapRingHom_single]; rfl

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
