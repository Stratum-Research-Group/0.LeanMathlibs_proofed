import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.DvrOfUniformizer
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.CenterOfIntegralClosure
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.DiscreteSubfieldReduction
open scoped NNReal
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.FiniteFractionRing
open Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure

section
variable {O Eb : Type u} [CommRing O] [IsDomain O] [Field Eb] (ι : O →+* Eb)
  (E₀ E : Subfield Eb) [Algebra O E] [Algebra (FractionRing O) E] [IsScalarTower O (FractionRing O) E]

theorem coe_algebraMap_div (hO : ∀ a : O, ((algebraMap O E a : E) : Eb) = ι a) (a b : O) :
    ((algebraMap (FractionRing O) E (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b) : E) : Eb) = ι a / ι b := by
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  show ((algebraMap O E a : E) : Eb) / ((algebraMap O E b : E) : Eb) = _
  rw [hO, hO]

theorem isAlgebraic_fractionRing (hO : ∀ a : O, ((algebraMap O E a : E) : Eb) = ι a) (hinj : Function.Injective ι)
    (hE₀ : ∀ x : Eb, x ∈ E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) (halg : ∀ x : Eb, IsAlgebraic E₀ x) (x : E) :
    IsAlgebraic (FractionRing O) x := by
  have hmem : ∀ a, ι a ∈ E₀ := fun a => (hE₀ _).2 ⟨a, 1, one_ne_zero, by simp⟩
  let ι₀ : O →+* E₀ := ι.codRestrict E₀ hmem
  have hι₀ : Function.Injective ι₀ := fun a b h => hinj (congrArg Subtype.val h)
  let f : FractionRing O →+* E₀ := IsFractionRing.lift hι₀
  have hf : ∀ a, f (algebraMap O (FractionRing O) a) = ι₀ a := IsFractionRing.lift_algebraMap hι₀
  refine IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := (algebraMap E Eb)) (halg x) ?_ (algebraMap E Eb).injective ?_
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, hb, rfl⟩ := (hE₀ y).1 hy
    refine ⟨algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b, Subtype.ext ?_⟩
    rw [map_div₀, hf, hf]
    rfl
  · refine IsLocalization.ringHom_ext (nonZeroDivisors O) (RingHom.ext fun a => ?_)
    show (algebraMap E₀ Eb) (f (algebraMap O (FractionRing O) a)) =
      (algebraMap E Eb) (algebraMap (FractionRing O) E (algebraMap O (FractionRing O) a))
    rw [hf, ← IsScalarTower.algebraMap_apply O (FractionRing O) E]
    exact (hO a).symm

theorem adjoin_eq_top_of_eq_closure (hO : ∀ a : O, ((algebraMap O E a : E) : Eb) = ι a)
    (hE₀ : ∀ x : Eb, x ∈ E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) (s : Finset Eb)
    (hs : E = Subfield.closure ((E₀ : Set Eb) ∪ (s : Set Eb))) :
    adjoin (FractionRing O) {x : E | (x : Eb) ∈ s} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ Subfield.closure ((E₀ : Set Eb) ∪ (s : Set Eb)) := hs ▸ hx
  have hback : ∀ y, y ∈ Subfield.closure ((E₀ : Set Eb) ∪ (s : Set Eb)) → y ∈ E := fun y hy => hs ▸ hy
  have hfr : ∀ (a b : O) (h : ι a / ι b ∈ E), (⟨ι a / ι b, h⟩ : E) ∈ adjoin (FractionRing O) {x : E | (x : Eb) ∈ s} := by
    intro a b h
    have : (⟨ι a / ι b, h⟩ : E) = algebraMap (FractionRing O) E (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b) :=
      Subtype.ext (coe_algebraMap_div ι E hO a b).symm
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  refine Subfield.closure_induction (motive := fun y _ => ∀ h : y ∈ E, (⟨y, h⟩ : E) ∈ adjoin (FractionRing O) {x : E | (x : Eb) ∈ s})
    ?_ ?_ ?_ ?_ ?_ ?_ hx' hx
  · rintro y (hy | hy) h
    · obtain ⟨a, b, -, rfl⟩ := (hE₀ y).1 hy
      exact hfr a b h
    · exact subset_adjoin _ _ hy
  · intro h
    exact one_mem _
  · intro y z hy hz ihy ihz h
    exact add_mem (ihy (hback y hy)) (ihz (hback z hz))
  · intro y hy ihy h
    exact neg_mem (ihy (hback y hy))
  · intro y hy ihy h
    exact inv_mem (ihy (hback y hy))
  · intro y z hy hz ihy ihz h
    exact mul_mem (ihy (hback y hy)) (ihz (hback z hz))

theorem finiteDimensional_fractionRing_of_eq_closure (hO : ∀ a : O, ((algebraMap O E a : E) : Eb) = ι a) (hinj : Function.Injective ι)
    (hE₀ : ∀ x : Eb, x ∈ E₀ ↔ ∃ a b : O, b ≠ 0 ∧ x = ι a / ι b) (halg : ∀ x : Eb, IsAlgebraic E₀ x) (s : Finset Eb)
    (hs : E = Subfield.closure ((E₀ : Set Eb) ∪ (s : Set Eb))) : FiniteDimensional (FractionRing O) E := by
  have hfin : Finite {x : E | (x : Eb) ∈ s} :=
    (Set.Finite.preimage (Subtype.val_injective.injOn) s.finite_toSet).to_subtype
  have h1 := finiteDimensional_adjoin (K := FractionRing O) (S := {x : E | (x : Eb) ∈ s})
    (fun x _ => (isAlgebraic_fractionRing ι E₀ E hO hinj hE₀ halg x).isIntegral)
  rw [adjoin_eq_top_of_eq_closure ι E₀ E hO hE₀ s hs] at h1
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := FractionRing O) (E := E)).toLinearEquiv

end
end Desingularization.SemistableReduction.NormalizedBlowups.FiniteFractionRing

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure Desingularization.SemistableReduction.NormalizedBlowups.FiniteFractionRing

theorem formValuationRingIsDVR : DiscreteSubfieldRingIsLocalizationOfIntegralClosure.{u} := by
  intro kk _ O _ _ _ g ι hg L₀
  have hmemE₀ : ∀ a, ι a ∈ g.F₀ := fun a => (hg.2.1 _).2 ⟨a, 1, one_ne_zero, by simp⟩
  let ιE : O →+* L₀.E := ι.codRestrict L₀.E (fun a => L₀.le (hmemE₀ a))
  have hιE : Function.Injective ιE := fun a b h => hg.1 (congrArg Subtype.val h)
  let aO : Algebra O L₀.E := ιE.toAlgebra
  have hιE' : Function.Injective (algebraMap O L₀.E) := hιE
  let aF : Algebra (FractionRing O) L₀.E := (IsFractionRing.lift hιE').toAlgebra
  have tower : IsScalarTower O (FractionRing O) L₀.E :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsFractionRing.lift_algebraMap hιE' a).symm)
  have hO : ∀ a : O, ((algebraMap O L₀.E a : L₀.E) : g.Eb) = ι a := fun _ => rfl
  obtain ⟨s, hs⟩ := L₀.fin
  have fd : FiniteDimensional (FractionRing O) L₀.E := finiteDimensional_fractionRing_of_eq_closure ι g.F₀ L₀.E hO hg.1 hg.2.1 g.algc s hs
  let v : Valuation L₀.E ℝ≥0 := g.vE.comap (algebraMap L₀.E g.Eb)
  have hv : ∀ a : O, v (algebraMap O L₀.E a) ≤ 1 := fun a => (hg.2.2.1 a).1
  have hm : ∀ a : O, v (algebraMap O L₀.E a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O := fun a => (hg.2.2.1 a).2
  have halgO : ∀ x : L₀.E, IsAlgebraic O x := fun x =>
    (IsFractionRing.isAlgebraic_iff O (FractionRing O) L₀.E).2 (isAlgebraic_fractionRing ι g.F₀ L₀.E hO hg.1 hg.2.1 g.algc x)
  have hmax := centerIntegralClosure_isMaximal v hv hm
  let j : Localization.AtPrime (centerIntegralClosure v hv) →+* g.Eb := (algebraMap L₀.E g.Eb).comp (localizationCenterToField v hv)
  have hj : Function.Injective j := (algebraMap L₀.E g.Eb).injective.comp (localizationCenterToField_injective v hv)
  have him : ∀ x : g.Eb, (∃ y, j y = x) ↔ (x ∈ L₀.E ∧ g.vE x ≤ 1) := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(localizationCenterToField v hv y).2, (exists_localizationCenterToField_eq_iff v hιE' hv halgO (localizationCenterToField v hv y)).1 ⟨y, rfl⟩⟩
    · rintro ⟨hxE, hx1⟩
      obtain ⟨z, hz⟩ := (exists_localizationCenterToField_eq_iff v hιE' hv halgO ⟨x, hxE⟩).2 hx1
      exact ⟨z, by show ((localizationCenterToField v hv z : L₀.E) : g.Eb) = x; rw [hz]⟩
  have : IsDomain (Localization.AtPrime (centerIntegralClosure v hv)) := hj.isDomain j
  have dvr := isDiscreteValuationRing_of_uniformizer g.vE L₀.E j hj him L₀.ϖ L₀.mem L₀.ne L₀.lt L₀.unif
  refine ⟨L₀.E, inferInstance, aO, aF, tower, fd, centerIntegralClosure v hv, hmax, dvr, j, hj, fun a => ?_, him⟩
  rw [IsScalarTower.algebraMap_apply O (integralClosure O L₀.E) (Localization.AtPrime (centerIntegralClosure v hv))]
  show ((localizationCenterToField v hv (algebraMap _ _ (algebraMap O (integralClosure O L₀.E) a)) : L₀.E) : g.Eb) = ι a
  rw [localizationCenterToField_algebraMap]
  rfl

end Desingularization.SemistableReduction.LevelIdeals
