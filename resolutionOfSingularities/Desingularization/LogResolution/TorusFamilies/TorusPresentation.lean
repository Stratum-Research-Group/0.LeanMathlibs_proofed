import Desingularization.LogResolution.TorusFamilies.TorusGradingTwist
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.Torification.TorusCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

lemma mul_mem_iSup_component (G : Desingularization.LogRegularModels.TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx (fun l f hf => ?_)
    (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction _ (motive := fun y => f * y ∈ ⨆ l, G.pc l) hy (fun m g hg => ?_)
    (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem (l + m) (G.mul l m f g hf hg)

def homogeneousSubalgebra (G : Desingularization.LogRegularModels.TorusGrading k K j) : Subalgebra k K :=
  Submodule.toSubalgebra (⨆ l, G.pc l) (Submodule.mem_iSup_of_mem 0 G.one) (fun _ _ => mul_mem_iSup_component G)

lemma twistLinear_mul (G : Desingularization.LogRegularModels.TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    twistLinear G (x * y) = twistLinear G x * twistLinear G y := by
  refine Submodule.iSup_induction _ (motive := fun x => twistLinear G (x * y) = twistLinear G x * twistLinear G y) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [add_mul, map_add, ha, hb, map_add, add_mul])
  refine Submodule.iSup_induction _ (motive := fun y => twistLinear G (f * y) = twistLinear G f * twistLinear G y) hy
    (fun m g hg => ?_) (by simp) (fun a b ha hb => by rw [mul_add, map_add, ha, hb, map_add, mul_add])
  rw [twistLinear_of_mem_component G _ _ (G.mul l m f g hf hg), twistLinear_of_mem_component G _ _ hf, twistLinear_of_mem_component G _ _ hg, character_add, map_mul]
  ring

lemma constantCoeff_twistLinear (G : Desingularization.LogRegularModels.TorusGrading k K j) {x : K} (hx : x ∈ ⨆ l, G.pc l) : constantCoeff (twistLinear G x) = x := by
  refine Submodule.iSup_induction _ (motive := fun x => constantCoeff (twistLinear G x) = x) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  rw [twistLinear_of_mem_component G _ _ hf, map_mul, constantCoeff_character]; simp

lemma twistLinear_one (G : Desingularization.LogRegularModels.TorusGrading k K j) : twistLinear G 1 = 1 := by
  rw [twistLinear_of_mem_component G 0 1 G.one, character_zero]; simp

noncomputable def homogeneousTwistAlgHom (G : Desingularization.LogRegularModels.TorusGrading k K j) : homogeneousSubalgebra G →ₐ[k] MvPowerSeries (Fin j) K :=
  AlgHom.ofLinearMap (twistLinear G ∘ₗ (homogeneousSubalgebra G).val.toLinearMap) (by simp [twistLinear_one])
    (fun x y => by simpa using twistLinear_mul G x.2 y.2)

lemma homogeneousTwistAlgHom_apply (G : Desingularization.LogRegularModels.TorusGrading k K j) (x : homogeneousSubalgebra G) : homogeneousTwistAlgHom G x = twistLinear G x := rfl

instance instIsFractionRingHomogeneousSubalgebra (G : Desingularization.LogRegularModels.TorusGrading k K j) : IsFractionRing (homogeneousSubalgebra G) K :=
  IsFractionRing.of_field (homogeneousSubalgebra G) K (fun z => by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)

lemma isUnit_homogeneousTwistAlgHom (G : Desingularization.LogRegularModels.TorusGrading k K j) (y : nonZeroDivisors (homogeneousSubalgebra G)) : IsUnit (homogeneousTwistAlgHom G y) := by
  refine isUnit_iff_constantCoeff.mpr ?_
  rw [homogeneousTwistAlgHom_apply, constantCoeff_twistLinear G (y : homogeneousSubalgebra G).2]
  refine isUnit_iff_ne_zero.mpr ?_
  have := nonZeroDivisors.ne_zero y.2
  exact fun e => this (Subtype.ext e)

noncomputable def twistAlgHom (G : Desingularization.LogRegularModels.TorusGrading k K j) : K →ₐ[k] MvPowerSeries (Fin j) K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (homogeneousSubalgebra G)) (isUnit_homogeneousTwistAlgHom G)

lemma twistAlgHom_coe_eq_twistLinear (G : Desingularization.LogRegularModels.TorusGrading k K j) (x : homogeneousSubalgebra G) : twistAlgHom G x = twistLinear G x := by
  rw [twistAlgHom, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ x

lemma twistAlgHom_of_mem_component (G : Desingularization.LogRegularModels.TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    twistAlgHom G f = C f * character K l := by
  have hS : f ∈ homogeneousSubalgebra G := Submodule.mem_iSup_of_mem l hf
  have := twistAlgHom_coe_eq_twistLinear G ⟨f, hS⟩
  simp only at this
  rw [this, twistLinear_of_mem_component G l f hf]

lemma constantCoeff_twistAlgHom (G : Desingularization.LogRegularModels.TorusGrading k K j) (x : K) : constantCoeff (twistAlgHom G x) = x := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have e : twistAlgHom G (a / b) * twistAlgHom G b = twistAlgHom G a := by rw [← map_mul, div_mul_cancel₀ _ hb0]
  have e2 := congrArg constantCoeff e
  rw [map_mul, twistAlgHom_coe_eq_twistLinear G ⟨b, hb⟩, twistAlgHom_coe_eq_twistLinear G ⟨a, ha⟩, constantCoeff_twistLinear G hb, constantCoeff_twistLinear G ha] at e2
  exact eq_div_of_mul_eq hb0 e2

noncomputable def torusPresentation (G : Desingularization.LogRegularModels.TorusGrading k K j) : Presentation k K where
  N := j
  τ := twistAlgHom G
  id0 := constantCoeff_twistAlgHom G
  T := 1
  ε := fun _ => true
  expand_radius := by simp

theorem isTorusPresentation_torusPresentation (G : Desingularization.LogRegularModels.TorusGrading k K j) : IsTorusPresentation G (torusPresentation G) := by
  refine ⟨rfl, fun _ => rfl, rfl, fun l f hf => ?_⟩
  have e : twistAlgHom G f * prodOneAddXPow K (fun i => (-l i).toNat) = C f * prodOneAddXPow K (fun i => (l i).toNat) := by
    rw [twistAlgHom_of_mem_component G l f hf, mul_assoc, character_mul_prodOneAddXPow]
  exact e

end
end Desingularization.LogResolution.Torification.TorusCharacters
