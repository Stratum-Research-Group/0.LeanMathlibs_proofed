import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.ValuativeVarietyCondition
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.isDomain_of_perfectValuation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := ⟨⟨0, 1, fun h => by
    have h' := congrArg Vp.v h
    rw [map_zero, map_one] at h'
    exact zero_ne_one h'⟩⟩
  have : NoZeroDivisors O := ⟨fun {a b} h => by
    have h' := congrArg Vp.v h
    rw [map_mul, map_zero, mul_eq_zero] at h'
    exact h'.imp (Vp.eq_zero _) (Vp.eq_zero _)⟩
  exact NoZeroDivisors.to_isDomain O

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.ideal_eq_of_locally_eq {X : Scheme.{u}} (I J : X.IdealSheafData) (W : X.affineOpens)
    (h : ∀ x ∈ (W : Set X), ∃ V : X.affineOpens, V ≤ W ∧ x ∈ (V : Set X) ∧ I.ideal V = J.ideal V) :
    I.ideal W = J.ideal W := by
  rw [W.2.ideal_ext_iff]
  intro x hx
  obtain ⟨V, hVW, hxV, hV⟩ := h x hx
  have e : ∀ K : X.IdealSheafData, (K.ideal W).map (X.presheaf.germ W x hx).hom =
      (K.ideal V).map (X.presheaf.germ V x hxV).hom := by
    intro K
    rw [← K.map_ideal hVW, Ideal.map_map, ← CommRingCat.hom_comp]
    congr 2
    exact (X.presheaf.germ_res (homOfLE hVW) x hxV).symm
  rw [e I, e J, hV]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.valuative_variety_condition (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqNearOfIdealNormEq.{u} p := by
  intro R I I' hI hI' Sg Zb hZc hZn H
  have hloc : ∀ ζ ∈ Sg, ∃ U : R.X.Opens, ζ ∈ U ∧
      ∀ W : R.X.affineOpens, W.1 ≤ U → I.ideal W = I'.ideal W := by
    intro ζ hζ
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.tilt_valuation_criterion p R I I' hI hI' ζ Zb hZc hZn ?_
    intro O _ _ _ Vp hAC hF1 σ hcl hgen
    have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.isDomain_of_perfectValuation Vp
    refine H O Vp hAC hF1 σ (fun x hx => (hcl x hx) ▸ hζ) ?_
    obtain ⟨x, hx⟩ := hgen
    intro hη
    exact hx (((genericPoint_specializes x).map σ.base.hom.continuous).mem_closed hZc hη)
  choose! U hU hUeq using hloc
  refine ⟨⨆ ζ : Sg, U ζ, fun ζ hζ => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨ζ, hζ⟩, hU ζ hζ⟩, ?_⟩
  intro W hW
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.ideal_eq_of_locally_eq I I' W fun x hx => ?_
  obtain ⟨⟨ζ, hζ⟩, hxζ⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW hx)
  obtain ⟨f, hfU, hxf⟩ := W.2.exists_basicOpen_le (V := U ζ) ⟨x, hxζ⟩ hx
  exact ⟨R.X.affineBasicOpen f, R.X.affineBasicOpen_le f, hxf, hUeq ζ hζ _ hfU⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.ValuativeVarietyCondition
