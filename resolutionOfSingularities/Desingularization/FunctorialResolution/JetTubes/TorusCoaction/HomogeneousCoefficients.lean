import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.WeightCoefficients
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {hρ : IsRepresentation S.ρ}

private theorem mem_coactionGrading_pc_iff (l : CharacterLattice S.jetData.rank) (f : S.AmbientFunctionField) :
    f ∈ (S.coactionGrading hρ).pc l ↔ IsWeightVector (S.coaction hρ) l f := by
  unfold Desingularization.FunctorialResolution.JetTubes.JetSetup.coactionGrading
  exact Classical.choose_spec (p := fun G : Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField (S.jetData.rank + 2) =>
    ∀ (l : Fin (S.jetData.rank + 2) → ℤ) (f : S.AmbientFunctionField), f ∈ G.pc l ↔ IsWeightVector (S.coaction hρ) l f) _ l f

private theorem counit_eq_sum_coeff {R : Type*} [CommRing R] {n : ℕ} (F : AddMonoidAlgebra R (Fin n → ℤ)) :
    counit n F = F.coeff.sum fun _ c => c := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  rw [map_finsuppSum]
  simp [counit, evalUnits_single]

private theorem baseEmbedding_eq_polynomialEmbed (h : MvPolynomial (Fin S.L) k) :
    S.baseEmbedding h = S.polynomialEmbed (MvPolynomial.rename Sum.inl h) := by
  simp [Desingularization.FunctorialResolution.JetTubes.JetSetup.baseEmbedding,
    Desingularization.FunctorialResolution.JetTubes.JetSetup.polynomialEmbed, MvPolynomial.rename_rename]

private theorem polynomialEmbed_injective : Function.Injective S.polynomialEmbed := by
  intro a b hab
  simp only [Desingularization.FunctorialResolution.JetTubes.JetSetup.polynomialEmbed, AlgHom.comp_apply,
    IsScalarTower.coe_toAlgHom'] at hab
  exact MvPolynomial.rename_injective _
    (Sum.elim_injective.mpr ⟨Sum.inl_injective, fun x y _ => Subsingleton.elim x y, fun _ _ => Sum.inl_ne_inr⟩)
    (IsFractionRing.injective _ _ hab)

theorem exists_coactionPoly_rename_eq_single (h : MvPolynomial (Fin S.L) k) (hH : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.baseEmbedding h)) :
    ∃ wh, coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h) := by
  classical
  obtain ⟨l₀, hl₀⟩ := hH
  set p : S.ParameterPolynomialRing := MvPolynomial.rename Sum.inl h with hp
  set P := coactionPoly S hρ p with hP
  have hmem : ∀ l, S.polynomialEmbed (P.coeff l) ∈ (S.coactionGrading hρ).pc l := fun l =>
    (mem_coactionGrading_pc_iff l _).2 (hasWeightCoeffs_coactionPoly p l)
  have hsum : S.polynomialEmbed p = ∑ l ∈ P.coeff.support, S.polynomialEmbed (P.coeff l) := by
    have hc := counit_coactionPoly (S := S) (hρ := hρ) p
    rw [counit_eq_sum_coeff] at hc
    rw [← map_sum]
    exact congrArg S.polynomialEmbed hc.symm
  have hp0 : S.polynomialEmbed p ∈ (S.coactionGrading hρ).pc l₀ := by
    rw [hp, ← baseEmbedding_eq_polynomialEmbed]
    exact hl₀
  have hzero : ∀ l, l ≠ l₀ → P.coeff l = 0 := by
    intro l hl
    by_contra hne
    have hls : l ∈ P.coeff.support := Finsupp.mem_support_iff.2 hne
    have hx : S.polynomialEmbed (P.coeff l) =
        S.polynomialEmbed p - ∑ l' ∈ P.coeff.support.erase l, S.polynomialEmbed (P.coeff l') := by
      rw [hsum, ← Finset.add_sum_erase _ _ hls]
      ring
    have hrest : S.polynomialEmbed p - ∑ l' ∈ P.coeff.support.erase l, S.polynomialEmbed (P.coeff l') ∈
        ⨆ j, ⨆ (_ : j ≠ l), (S.coactionGrading hρ).pc j := by
      refine Submodule.sub_mem _ (Submodule.mem_iSup_of_mem l₀ (Submodule.mem_iSup_of_mem (Ne.symm hl) hp0))
        (Submodule.sum_mem _ fun l' hl' => ?_)
      exact Submodule.mem_iSup_of_mem l' (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl') (hmem l'))
    have h0 : S.polynomialEmbed (P.coeff l) = 0 :=
      (Submodule.disjoint_def.1 ((S.coactionGrading hρ).indep l)) _ (hmem l) (hx ▸ hrest)
    exact hne (polynomialEmbed_injective (by rw [h0, map_zero]))
  have hP1 : P = single l₀ (P.coeff l₀) := by
    apply AddMonoidAlgebra.ext
    ext l
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hl : l = l₀
    · subst hl
      simp
    · rw [hzero l hl, Finsupp.single_apply, if_neg (Ne.symm hl)]
  have hc : P.coeff l₀ = p := by
    have hc := counit_coactionPoly (S := S) (hρ := hρ) p
    rw [← hP, hP1] at hc
    simpa [counit, evalUnits_single] using hc
  exact ⟨l₀, hP1.trans (by rw [hc])⟩

variable (h : MvPolynomial (Fin S.L) k) {wh : CharacterLattice S.jetData.rank}
  (hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h))
  (hh : S.baseEmbedding h ≠ 0)

private theorem coe_coeff_coactionBase (z : S.chartDilatation h) (l : CharacterLattice S.jetData.rank) :
    (((coactionBase S hρ h hwh z).coeff l : S.chartDilatation h) : LocalizationAtT S h) =
      (coactionLocalization S hρ h hwh (z : LocalizationAtT S h)).coeff l :=
  rfl

private theorem hasWeightCoeffs_coactionBase (z : S.chartDilatation h) :
    HasWeightCoeffs S hρ (Desingularization.FunctorialResolution.JetTubes.JetSetup.subringToField hh) (coactionBase S hρ h hwh z) := by
  intro l
  have hw := hasWeightCoeffs_coactionLocalization h hwh hh (z : LocalizationAtT S h) l
  rwa [← coe_coeff_coactionBase] at hw

theorem hasWeightCoeffs_coactionChart (f : S.DilatationPolynomialRing h) : HasWeightCoeffs S hρ (Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh) (coactionChart S hρ h hwh f) := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have hC : coactionChart S hρ h hwh (MvPolynomial.C z) =
        mapRingHom _ MvPolynomial.C (coactionBase S hρ h hwh z) := by
      simp [coactionChart]
    rw [hC]
    refine hasWeightCoeffs_map _ ?_ (hasWeightCoeffs_coactionBase h hwh hh z)
    ext x
    simp [Desingularization.FunctorialResolution.JetTubes.JetSetup.toField]
  | add p q hp hq =>
    rw [map_add]
    exact hasWeightCoeffs_add hp hq
  | mul_X p j hp =>
    rw [map_mul]
    have hX : coactionChart S hρ h hwh (MvPolynomial.X j) = single (weightVar j) (MvPolynomial.X j) := by
      simp [coactionChart]
    rw [hX]
    refine hasWeightCoeffs_mul hp (hasWeightCoeffs_single _ _ ?_)
    have ht : Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (MvPolynomial.X j) =
        S.ambientCoordinate (Sum.inr (Sum.inr j)) := by
      simp [Desingularization.FunctorialResolution.JetTubes.JetSetup.toField]
    rw [ht]
    exact isWeight_transverse_coordinate S.ρ hρ S.M j

theorem isHomogeneous_coeff_coactionChart (f : S.DilatationPolynomialRing h) (l : CharacterLattice S.jetData.rank) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh ((coactionChart S hρ h hwh f).coeff l)) := by
  exact ⟨l, (mem_coactionGrading_pc_iff l _).2 (hasWeightCoeffs_coactionChart h hwh hh f l)⟩

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
