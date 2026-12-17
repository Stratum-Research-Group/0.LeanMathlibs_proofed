import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CharacterExpansion
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

lemma mul_mem_iSup_component (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx (fun l f hf => ?_)
    (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction _ (motive := fun y => f * y ∈ ⨆ l, G.pc l) hy (fun m g hg => ?_)
    (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem (l + m) (G.mul l m f g hf hg)

def homogeneousSubalgebra (G : TorusGrading k K j) : Subalgebra k K :=
  Submodule.toSubalgebra (⨆ l, G.pc l) (Submodule.mem_iSup_of_mem 0 G.one) (fun _ _ => mul_mem_iSup_component G)

lemma characterExpansion_mul (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    characterExpansion G (x * y) = characterExpansion G x * characterExpansion G y := by
  refine Submodule.iSup_induction _ (motive := fun x => characterExpansion G (x * y) = characterExpansion G x * characterExpansion G y) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [add_mul, map_add, ha, hb, map_add, add_mul])
  refine Submodule.iSup_induction _ (motive := fun y => characterExpansion G (f * y) = characterExpansion G f * characterExpansion G y) hy
    (fun m g hg => ?_) (by simp) (fun a b ha hb => by rw [mul_add, map_add, ha, hb, map_add, mul_add])
  rw [characterExpansion_of_mem_component G _ _ (G.mul l m f g hf hg), characterExpansion_of_mem_component G _ _ hf, characterExpansion_of_mem_component G _ _ hg, character_add, map_mul]
  ring

lemma constantCoeff_characterExpansion (G : TorusGrading k K j) {x : K} (hx : x ∈ ⨆ l, G.pc l) : constantCoeff (characterExpansion G x) = x := by
  refine Submodule.iSup_induction _ (motive := fun x => constantCoeff (characterExpansion G x) = x) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  rw [characterExpansion_of_mem_component G _ _ hf, map_mul, constantCoeff_character]; simp

lemma characterExpansion_one (G : TorusGrading k K j) : characterExpansion G 1 = 1 := by
  rw [characterExpansion_of_mem_component G 0 1 G.one, character_zero]; simp

noncomputable def homogeneousSubalgebraToPowerSeries (G : TorusGrading k K j) : homogeneousSubalgebra G →ₐ[k] MvPowerSeries (Fin j) K :=
  AlgHom.ofLinearMap (characterExpansion G ∘ₗ (homogeneousSubalgebra G).val.toLinearMap) (by simp [characterExpansion_one])
    (fun x y => by simpa using characterExpansion_mul G x.2 y.2)

lemma homogeneousSubalgebraToPowerSeries_apply (G : TorusGrading k K j) (x : homogeneousSubalgebra G) : homogeneousSubalgebraToPowerSeries G x = characterExpansion G x := rfl

instance instIsFractionRingHomogeneousSubalgebra (G : TorusGrading k K j) : IsFractionRing (homogeneousSubalgebra G) K :=
  IsFractionRing.of_field (homogeneousSubalgebra G) K (fun z => by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)

lemma isUnit_homogeneousSubalgebraToPowerSeries (G : TorusGrading k K j) (y : nonZeroDivisors (homogeneousSubalgebra G)) : IsUnit (homogeneousSubalgebraToPowerSeries G y) := by
  refine isUnit_iff_constantCoeff.mpr ?_
  rw [homogeneousSubalgebraToPowerSeries_apply, constantCoeff_characterExpansion G (y : homogeneousSubalgebra G).2]
  refine isUnit_iff_ne_zero.mpr ?_
  have := nonZeroDivisors.ne_zero y.2
  exact fun e => this (Subtype.ext e)

noncomputable def torusAction (G : TorusGrading k K j) : K →ₐ[k] MvPowerSeries (Fin j) K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (homogeneousSubalgebra G)) (isUnit_homogeneousSubalgebraToPowerSeries G)

noncomputable def torusActionPrimeField (G : TorusGrading k K j) : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin j) K :=
  (torusAction G).restrictScalars (⊥ : Subfield k)

lemma torusActionPrimeField_coe_eq_characterExpansion (G : TorusGrading k K j) (x : homogeneousSubalgebra G) : torusActionPrimeField G x = characterExpansion G x := by
  rw [torusActionPrimeField, AlgHom.restrictScalars_apply, torusAction, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ x

lemma torusActionPrimeField_of_mem_component (G : TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    torusActionPrimeField G f = C f * character K l := by
  have hS : f ∈ homogeneousSubalgebra G := Submodule.mem_iSup_of_mem l hf
  have := torusActionPrimeField_coe_eq_characterExpansion G ⟨f, hS⟩
  simp only at this
  rw [this, characterExpansion_of_mem_component G l f hf]

lemma constantCoeff_torusActionPrimeField (G : TorusGrading k K j) (x : K) : constantCoeff (torusActionPrimeField G x) = x := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have e : torusActionPrimeField G (a / b) * torusActionPrimeField G b = torusActionPrimeField G a := by rw [← map_mul, div_mul_cancel₀ _ hb0]
  have e2 := congrArg constantCoeff e
  rw [map_mul, torusActionPrimeField_coe_eq_characterExpansion G ⟨b, hb⟩, torusActionPrimeField_coe_eq_characterExpansion G ⟨a, ha⟩, constantCoeff_characterExpansion G hb, constantCoeff_characterExpansion G ha] at e2
  exact eq_div_of_mul_eq hb0 e2

noncomputable def torusPresentation (G : TorusGrading k K j) : LocalPresentation k K where
  N := j
  τ := torusActionPrimeField G
  id0 := constantCoeff_torusActionPrimeField G
  T := 1
  ε := fun _ => true
  apply_radius := by simp

theorem isTorusPresentation_torusPresentation (G : TorusGrading k K j) : IsTorusPresentation G (torusPresentation G) := by
  refine ⟨rfl, fun _ => rfl, rfl, fun l f hf => ?_⟩
  have e : torusActionPrimeField G f * prodOneAddXPow K (fun i => (-l i).toNat) = C f * prodOneAddXPow K (fun i => (l i).toNat) := by
    rw [torusActionPrimeField_of_mem_component G l f hf, mul_assoc, character_mul_prodOneAddXPow]
  exact e

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
