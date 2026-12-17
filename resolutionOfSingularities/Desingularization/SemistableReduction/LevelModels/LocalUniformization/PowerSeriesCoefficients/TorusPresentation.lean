import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorusGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

lemma mul_mem_iSup_component (G : TorusGrading vk K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx (fun l f hf => ?_)
    (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction _ (motive := fun y => f * y ∈ ⨆ l, G.pc l) hy (fun m g hg => ?_)
    (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem (l + m) (G.mul l m f g hf hg)

def homogeneousSubalgebra (G : TorusGrading vk K j) : Subalgebra k K :=
  Submodule.toSubalgebra (⨆ l, G.pc l) (Submodule.mem_iSup_of_mem 0 G.one) (fun _ _ => mul_mem_iSup_component G)

lemma toMvPowerSeriesLinear_mul (G : TorusGrading vk K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    toMvPowerSeriesLinear G (x * y) = toMvPowerSeriesLinear G x * toMvPowerSeriesLinear G y := by
  refine Submodule.iSup_induction _ (motive := fun x => toMvPowerSeriesLinear G (x * y) = toMvPowerSeriesLinear G x * toMvPowerSeriesLinear G y) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [add_mul, map_add, ha, hb, map_add, add_mul])
  refine Submodule.iSup_induction _ (motive := fun y => toMvPowerSeriesLinear G (f * y) = toMvPowerSeriesLinear G f * toMvPowerSeriesLinear G y) hy
    (fun m g hg => ?_) (by simp) (fun a b ha hb => by rw [mul_add, map_add, ha, hb, map_add, mul_add])
  rw [toMvPowerSeriesLinear_of_mem_component G _ _ (G.mul l m f g hf hg), toMvPowerSeriesLinear_of_mem_component G _ _ hf, toMvPowerSeriesLinear_of_mem_component G _ _ hg, character_add, map_mul]
  ring

lemma constantCoeff_toMvPowerSeriesLinear (G : TorusGrading vk K j) {x : K} (hx : x ∈ ⨆ l, G.pc l) : constantCoeff (toMvPowerSeriesLinear G x) = x := by
  refine Submodule.iSup_induction _ (motive := fun x => constantCoeff (toMvPowerSeriesLinear G x) = x) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  rw [toMvPowerSeriesLinear_of_mem_component G _ _ hf, map_mul, constantCoeff_character]; simp

lemma toMvPowerSeriesLinear_one (G : TorusGrading vk K j) : toMvPowerSeriesLinear G 1 = 1 := by
  rw [toMvPowerSeriesLinear_of_mem_component G 0 1 G.one, character_zero]; simp

noncomputable def homogeneousSubalgebraToMvPowerSeries (G : TorusGrading vk K j) : homogeneousSubalgebra G →ₐ[k] MvPowerSeries (Fin j) K :=
  AlgHom.ofLinearMap (toMvPowerSeriesLinear G ∘ₗ (homogeneousSubalgebra G).val.toLinearMap) (by simp [toMvPowerSeriesLinear_one])
    (fun x y => by simpa using toMvPowerSeriesLinear_mul G x.2 y.2)

lemma homogeneousSubalgebraToMvPowerSeries_apply (G : TorusGrading vk K j) (x : homogeneousSubalgebra G) : homogeneousSubalgebraToMvPowerSeries G x = toMvPowerSeriesLinear G x := rfl

instance instIsFractionRingHomogeneousSubalgebra (G : TorusGrading vk K j) : IsFractionRing (homogeneousSubalgebra G) K :=
  IsFractionRing.of_field (homogeneousSubalgebra G) K (fun z => by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)

lemma isUnit_homogeneousSubalgebraToMvPowerSeries (G : TorusGrading vk K j) (y : nonZeroDivisors (homogeneousSubalgebra G)) : IsUnit (homogeneousSubalgebraToMvPowerSeries G y) := by
  refine isUnit_iff_constantCoeff.mpr ?_
  rw [homogeneousSubalgebraToMvPowerSeries_apply, constantCoeff_toMvPowerSeriesLinear G (y : homogeneousSubalgebra G).2]
  refine isUnit_iff_ne_zero.mpr ?_
  have := nonZeroDivisors.ne_zero y.2
  exact fun e => this (Subtype.ext e)

noncomputable def torusAlgHom (G : TorusGrading vk K j) : K →ₐ[k] MvPowerSeries (Fin j) K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (homogeneousSubalgebra G)) (isUnit_homogeneousSubalgebraToMvPowerSeries G)

lemma torusAlgHom_eq_toMvPowerSeriesLinear (G : TorusGrading vk K j) (x : homogeneousSubalgebra G) : torusAlgHom G x = toMvPowerSeriesLinear G x := by
  rw [torusAlgHom, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ x

lemma torusAlgHom_of_mem_component (G : TorusGrading vk K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    torusAlgHom G f = C f * character K l := by
  have hS : f ∈ homogeneousSubalgebra G := Submodule.mem_iSup_of_mem l hf
  have := torusAlgHom_eq_toMvPowerSeriesLinear G ⟨f, hS⟩
  simp only at this
  rw [this, toMvPowerSeriesLinear_of_mem_component G l f hf]

lemma constantCoeff_torusAlgHom (G : TorusGrading vk K j) (x : K) : constantCoeff (torusAlgHom G x) = x := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have e : torusAlgHom G (a / b) * torusAlgHom G b = torusAlgHom G a := by rw [← map_mul, div_mul_cancel₀ _ hb0]
  have e2 := congrArg constantCoeff e
  rw [map_mul, torusAlgHom_eq_toMvPowerSeriesLinear G ⟨b, hb⟩, torusAlgHom_eq_toMvPowerSeriesLinear G ⟨a, ha⟩, constantCoeff_toMvPowerSeriesLinear G hb, constantCoeff_toMvPowerSeriesLinear G ha] at e2
  exact eq_div_of_mul_eq hb0 e2

lemma exists_finset_coeff_torusAlgHom_mem_subfield (G : TorusGrading vk K j) {a : K} (ha : a ∈ ⨆ l, G.pc l) :
    ∃ H : Finset K, ∀ L : Subfield K, (∀ h ∈ H, h ∈ L) → ∀ d, coeff d (torusAlgHom G a) ∈ L := by
  classical
  induction ha using Submodule.iSup_induction' with
  | mem l f hf =>
    refine ⟨{f}, fun L hL d => ?_⟩
    rw [torusAlgHom_of_mem_component G l f hf, coeff_C_mul, character, coeff_map]
    exact L.mul_mem (hL f (Finset.mem_singleton_self f)) (intCast_mem L _)
  | zero => exact ⟨∅, fun L _ d => by rw [map_zero, map_zero]; exact L.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨H₁, h₁⟩ := hx
    obtain ⟨H₂, h₂⟩ := hy
    refine ⟨H₁ ∪ H₂, fun L hL d => ?_⟩
    rw [map_add, map_add]
    exact L.add_mem (h₁ L (fun h hh => hL h (Finset.mem_union_left _ hh)) d)
      (h₂ L (fun h hh => hL h (Finset.mem_union_right _ hh)) d)

theorem mapsFieldOfDefinitionToPowerSeries_torusAlgHom (G : TorusGrading vk K j) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk) (hK : Algebra.EssFiniteType k K) : MapsFieldOfDefinitionToPowerSeries vk ⇑(torusAlgHom G) := by
  classical
  obtain ⟨K₀, hK₀⟩ := hL hK
  obtain ⟨S, hS⟩ := hK₀.fg
  have hfrac : ∀ s : K, ∃ a ∈ ⨆ l, G.pc l, ∃ b ∈ ⨆ l, G.pc l, b ≠ 0 ∧ s = a / b := G.frac
  choose a ha b hb hb0 hab using hfrac
  have hHa : ∀ s : K, ∃ H : Finset K, ∀ L : Subfield K, (∀ h ∈ H, h ∈ L) →
      (∀ d, coeff d (torusAlgHom G (a s)) ∈ L) ∧ ∀ d, coeff d (torusAlgHom G (b s)) ∈ L := by
    intro s
    obtain ⟨H₁, h₁⟩ := exists_finset_coeff_torusAlgHom_mem_subfield G (ha s)
    obtain ⟨H₂, h₂⟩ := exists_finset_coeff_torusAlgHom_mem_subfield G (hb s)
    exact ⟨H₁ ∪ H₂, fun L hL => ⟨h₁ L (fun h hh => hL h (Finset.mem_union_left _ hh)),
      h₂ L (fun h hh => hL h (Finset.mem_union_right _ hh))⟩⟩
  choose Hs hHs using hHa
  obtain ⟨Cs, hLC, hMemAdjoin⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hK₀ (S.biUnion Hs)
  set L := Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' (Cs : Set k)) with hLdef
  have hK₀L : ∀ x ∈ K₀, x ∈ L := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hτc : ∀ x : k, torusAlgHom G (algebraMap k K x) = C (algebraMap k K x) := by
    intro x
    rw [(torusAlgHom G).commutes]
    first
      | exact MvPowerSeries.algebraMap_apply ..
      | rfl
  refine mapsFieldOfDefinitionToPowerSeries_of_generators (torusAlgHom G) (constantCoeff_torusAlgHom G) hLC
    (algebraMap k K '' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪ (S : Set K) ∪ algebraMap k K '' (Cs : Set k)) ?_ ?_
  · rw [hLdef, Subfield.closure_le]
    rintro x (hx | ⟨c, hc, rfl⟩)
    · have hx' : x ∈ Subfield.closure (algebraMap k K '' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk : Set k) ∪ (S : Set K)) := by
        rw [← hS]; exact hx
      exact Subfield.closure_mono (fun y hy => Or.inl hy) hx'
    · exact Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  · rintro f ((⟨e, he, rfl⟩ | hfS) | ⟨c, hc, rfl⟩) d
    · rw [hτc, coeff_C]
      split_ifs
      · exact hK₀L _ (by rw [hS]; exact Subfield.subset_closure (Or.inl ⟨e, he, rfl⟩))
      · exact L.zero_mem
    · have hL' : ∀ h ∈ Hs f, h ∈ L := fun h hh => hMemAdjoin h (Finset.mem_biUnion.2 ⟨f, hfS, hh⟩)
      obtain ⟨h1, h2⟩ := hHs f L hL'
      have hb' : constantCoeff (torusAlgHom G (b f)) ≠ 0 := by rw [constantCoeff_torusAlgHom]; exact hb0 f
      have hfb : f * b f = a f := (eq_div_iff (hb0 f)).1 (hab f)
      have e1 : torusAlgHom G f * torusAlgHom G (b f) = torusAlgHom G (a f) := by rw [← map_mul, hfb]
      have e : torusAlgHom G f = torusAlgHom G (a f) * (torusAlgHom G (b f))⁻¹ := by
        rw [← e1, mul_assoc, MvPowerSeries.mul_inv_cancel _ hb', mul_one]
      rw [e, coeff_mul]
      exact sum_mem fun p _ => L.mul_mem (h1 _) (coeff_inv_mem L h2 _)
    · rw [hτc, coeff_C]
      split_ifs
      · exact Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
      · exact L.zero_mem

noncomputable def torusPresentation (G : TorusGrading vk K j) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk) (hK : Algebra.EssFiniteType k K) : LocalPresentation vk K where
  N := j
  τ := torusAlgHom G
  id0 := constantCoeff_torusAlgHom G
  T := 1
  ε := fun _ => true
  expansion_radius := by simp
  lev := mapsFieldOfDefinitionToPowerSeries_torusAlgHom G hL hK

theorem isTorusPresentation_torusPresentation (G : TorusGrading vk K j) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk) (hK : Algebra.EssFiniteType k K) :
    IsTorusPresentation G (torusPresentation G hL hK) := by
  refine ⟨rfl, fun _ => rfl, rfl, fun l f hf => ?_⟩
  have e : torusAlgHom G f * prodOneAddXPow K (fun i => (-l i).toNat) = C f * prodOneAddXPow K (fun i => (l i).toNat) := by
    rw [torusAlgHom_of_mem_component G l f hf, mul_assoc, character_mul_prodOneAddXPow]
  exact e

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
