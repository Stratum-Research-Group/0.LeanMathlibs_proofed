import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousComponentsInMonomialIdeal
import Desingularization.LogResolution.TorusFamilies.CharacterCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

noncomputable def componentToSeries (G : TorusGrading k K j) (l : Fin j → ℤ) : G.pc l →ₗ[k] MvPowerSeries (Fin j) K :=
  (LinearMap.mulRight k (Desingularization.LogResolution.Torification.TorusCharacters.character K l)) ∘ₗ
    ((Algebra.ofId K (MvPowerSeries (Fin j) K)).restrictScalars k).toLinearMap ∘ₗ (G.pc l).subtype

lemma componentToSeries_apply (G : TorusGrading k K j) (l : Fin j → ℤ) (f : G.pc l) :
    componentToSeries G l f = C (f : K) * Desingularization.LogResolution.Torification.TorusCharacters.character K l := by
  simp only [componentToSeries, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
    AlgHom.restrictScalars_apply, Algebra.ofId_apply, LinearMap.mulRight_apply]
  rfl

noncomputable def directSumToField (G : TorusGrading k K j) : (Π₀ l, G.pc l) →ₗ[k] K := DFinsupp.lsum ℕ fun l => (G.pc l).subtype

noncomputable def directSumToSeries (G : TorusGrading k K j) : (Π₀ l, G.pc l) →ₗ[k] MvPowerSeries (Fin j) K := DFinsupp.lsum ℕ (componentToSeries G)

lemma directSumToField_injective (G : TorusGrading k K j) : Function.Injective (directSumToField G) := G.indep.dfinsupp_lsum_injective

lemma mem_iSup_piece_iff (G : TorusGrading k K j) (x : K) : x ∈ ⨆ l, G.pc l ↔ ∃ d, directSumToField G d = x :=
  Submodule.mem_iSup_iff_exists_dfinsupp _ x

open Classical in
noncomputable def toSeriesFun (G : TorusGrading k K j) (x : K) : MvPowerSeries (Fin j) K :=
  if h : ∃ d, directSumToField G d = x then directSumToSeries G h.choose else 0

lemma toSeriesFun_directSumToField (G : TorusGrading k K j) (d : Π₀ l, G.pc l) : toSeriesFun G (directSumToField G d) = directSumToSeries G d := by
  have h : ∃ e, directSumToField G e = directSumToField G d := ⟨d, rfl⟩
  rw [toSeriesFun, dif_pos h, directSumToField_injective G h.choose_spec]

lemma toSeriesFun_zero (G : TorusGrading k K j) : toSeriesFun G 0 = 0 := by
  have := toSeriesFun_directSumToField G 0
  rwa [map_zero, map_zero] at this

lemma toSeriesFun_add (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    toSeriesFun G (x + y) = toSeriesFun G x + toSeriesFun G y := by
  obtain ⟨d, rfl⟩ := (mem_iSup_piece_iff G x).mp hx
  obtain ⟨e, rfl⟩ := (mem_iSup_piece_iff G y).mp hy
  rw [← map_add, toSeriesFun_directSumToField, toSeriesFun_directSumToField, toSeriesFun_directSumToField, map_add]

lemma toSeriesFun_of_mem_piece (G : TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    toSeriesFun G f = C f * Desingularization.LogResolution.Torification.TorusCharacters.character K l := by
  have hL : directSumToField G (DFinsupp.single l ⟨f, hf⟩) = f := by simp [directSumToField]
  calc toSeriesFun G f = toSeriesFun G (directSumToField G (DFinsupp.single l ⟨f, hf⟩)) := by rw [hL]
    _ = _ := by rw [toSeriesFun_directSumToField, directSumToSeries, DFinsupp.lsum_single, componentToSeries_apply]

lemma mul_mem_iSup_piece (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx (fun l f hf => ?_)
    (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction _ (motive := fun y => f * y ∈ ⨆ l, G.pc l) hy (fun m g hg => ?_)
    (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem (l + m) (G.mul l m f g hf hg)

lemma toSeriesFun_mul (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    toSeriesFun G (x * y) = toSeriesFun G x * toSeriesFun G y := by
  induction hx using Submodule.iSup_induction' with
  | mem l f hf =>
    induction hy using Submodule.iSup_induction' with
    | mem m g hg =>
      rw [toSeriesFun_of_mem_piece G _ _ (G.mul l m f g hf hg), toSeriesFun_of_mem_piece G _ _ hf, toSeriesFun_of_mem_piece G _ _ hg,
        Desingularization.LogResolution.Torification.TorusCharacters.character_add, map_mul]
      ring
    | zero => rw [mul_zero, toSeriesFun_zero, mul_zero]
    | add a b ha hb iha ihb =>
      have hf' : f ∈ ⨆ l, G.pc l := Submodule.mem_iSup_of_mem l hf
      rw [mul_add, toSeriesFun_add G (mul_mem_iSup_piece G hf' ha) (mul_mem_iSup_piece G hf' hb), iha, ihb, toSeriesFun_add G ha hb,
        mul_add]
  | zero => rw [zero_mul, toSeriesFun_zero, zero_mul]
  | add a b ha hb iha ihb =>
    rw [add_mul, toSeriesFun_add G (mul_mem_iSup_piece G ha hy) (mul_mem_iSup_piece G hb hy), iha, ihb, toSeriesFun_add G ha hb, add_mul]

lemma constantCoeff_toSeriesFun (G : TorusGrading k K j) {x : K} (hx : x ∈ ⨆ l, G.pc l) : constantCoeff (toSeriesFun G x) = x := by
  induction hx using Submodule.iSup_induction' with
  | mem l f hf => rw [toSeriesFun_of_mem_piece G _ _ hf, map_mul, Desingularization.LogResolution.Torification.TorusCharacters.constantCoeff_character]; simp
  | zero => rw [toSeriesFun_zero, map_zero]
  | add a b ha hb iha ihb => rw [toSeriesFun_add G ha hb, map_add, iha, ihb]

lemma toSeriesFun_one (G : TorusGrading k K j) : toSeriesFun G 1 = 1 := by
  rw [toSeriesFun_of_mem_piece G 0 1 G.one, Desingularization.LogResolution.Torification.TorusCharacters.character_zero]; simp

def homogeneousSubalgebra (G : TorusGrading k K j) : Subalgebra k K :=
  Submodule.toSubalgebra (⨆ l, G.pc l) (Submodule.mem_iSup_of_mem 0 G.one) (fun _ _ => mul_mem_iSup_piece G)

lemma algebraMap_mem_piece_zero (G : TorusGrading k K j) (c : k) : algebraMap k K c ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one

noncomputable def homogeneousSubalgebraToSeries (G : TorusGrading k K j) : homogeneousSubalgebra G →ₐ[k] MvPowerSeries (Fin j) K where
  toFun x := toSeriesFun G x
  map_one' := toSeriesFun_one G
  map_mul' x y := toSeriesFun_mul G x.2 y.2
  map_zero' := toSeriesFun_zero G
  map_add' x y := toSeriesFun_add G x.2 y.2
  commutes' c := by
    change toSeriesFun G (algebraMap k K c) = _
    rw [toSeriesFun_of_mem_piece G 0 _ (algebraMap_mem_piece_zero G c), Desingularization.LogResolution.Torification.TorusCharacters.character_zero, mul_one,
      MvPowerSeries.algebraMap_apply]

lemma homogeneousSubalgebraToSeries_apply (G : TorusGrading k K j) (x : homogeneousSubalgebra G) : homogeneousSubalgebraToSeries G x = toSeriesFun G x := rfl

instance instIsFractionRingHomogeneousSubalgebra (G : TorusGrading k K j) : IsFractionRing (homogeneousSubalgebra G) K :=
  IsFractionRing.of_field (homogeneousSubalgebra G) K (fun z => by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)

lemma isUnit_homogeneousSubalgebraToSeries (G : TorusGrading k K j) (y : nonZeroDivisors (homogeneousSubalgebra G)) : IsUnit (homogeneousSubalgebraToSeries G y) := by
  refine isUnit_iff_constantCoeff.mpr ?_
  rw [homogeneousSubalgebraToSeries_apply, constantCoeff_toSeriesFun G (y : homogeneousSubalgebra G).2]
  refine isUnit_iff_ne_zero.mpr ?_
  have := nonZeroDivisors.ne_zero y.2
  exact fun e => this (Subtype.ext e)

noncomputable def torusSeries (G : TorusGrading k K j) : K →ₐ[k] MvPowerSeries (Fin j) K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (homogeneousSubalgebra G)) (isUnit_homogeneousSubalgebraToSeries G)

lemma torusSeries_eq_toSeriesFun (G : TorusGrading k K j) (x : homogeneousSubalgebra G) : torusSeries G x = toSeriesFun G x := by
  rw [torusSeries, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ x

lemma torusSeries_of_mem_piece (G : TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    torusSeries G f = C f * Desingularization.LogResolution.Torification.TorusCharacters.character K l := by
  have hS : f ∈ homogeneousSubalgebra G := Submodule.mem_iSup_of_mem l hf
  have := torusSeries_eq_toSeriesFun G ⟨f, hS⟩
  simp only at this
  rw [this, toSeriesFun_of_mem_piece G l f hf]

lemma constantCoeff_torusSeries (G : TorusGrading k K j) (x : K) : constantCoeff (torusSeries G x) = x := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have e : torusSeries G (a / b) * torusSeries G b = torusSeries G a := by rw [← map_mul, div_mul_cancel₀ _ hb0]
  have e2 := congrArg constantCoeff e
  rw [map_mul, torusSeries_eq_toSeriesFun G ⟨b, hb⟩, torusSeries_eq_toSeriesFun G ⟨a, ha⟩, constantCoeff_toSeriesFun G hb, constantCoeff_toSeriesFun G ha] at e2
  exact eq_div_of_mul_eq hb0 e2

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
