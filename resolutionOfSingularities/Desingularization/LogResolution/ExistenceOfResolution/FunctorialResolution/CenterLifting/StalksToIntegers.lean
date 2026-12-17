import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.StalksToIntegers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (w : S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalkToIntegers (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) (a : S.presheaf.stalk w) :
    ∃ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ, ∃ hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom a) ∈ P.R, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) y = P.η ⟨_, hm⟩ := by
  have hmem : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom a) ∈ M.point w := Algebra.subset_adjoin ⟨a, rfl⟩
  have hm := hc.1 hmem
  have hv := (hc.2 _ hmem).1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.pointValuation_eq P hm] at hv
  obtain ⟨y, hy⟩ := (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P.ξ P.dist).2.2.2.2.2.2 _).mp (by exact_mod_cast hv)
  exact ⟨y, hm, hy⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) (a : S.presheaf.stalk w) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalkToIntegers M P w hc a).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) (a : S.presheaf.stalk w) :
    ∃ hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom a) ∈ P.R,
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun M P w hc a) = P.η ⟨_, hm⟩ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalkToIntegers M P w hc a).choose_spec

omit [IsIntegral S] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)) := by
  have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P.ξ P.dist).2.1
  exact IsFractionRing.injective _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_eq (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) (a : S.presheaf.stalk w) (hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom a) ∈ P.R) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun M P w hc a) = P.η ⟨_, hm⟩ := by
  obtain ⟨_, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc a
  exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) : S.presheaf.stalk w →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun M P w hc
  map_one' := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective (P := P)
    obtain ⟨hm, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc 1
    have : (⟨M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom 1), hm⟩ : P.R) = 1 := Subtype.ext (by simp)
    rw [h, this, map_one, map_one]
  map_mul' a b := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective (P := P)
    obtain ⟨hm, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc (a * b)
    obtain ⟨ha, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc a
    obtain ⟨hb, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc b
    rw [h, map_mul (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)), h1, h2, ← map_mul P.η]
    congr 1
    exact Subtype.ext (by simp)
  map_zero' := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective (P := P)
    obtain ⟨hm, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc 0
    have : (⟨M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom 0), hm⟩ : P.R) = 0 := Subtype.ext (by simp)
    rw [h, this, map_zero, map_zero]
  map_add' a b := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective (P := P)
    obtain ⟨hm, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc (a + b)
    obtain ⟨ha, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc a
    obtain ⟨hb, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_spec M P w hc b
    rw [h, map_add (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)), h1, h2, ← map_add P.η]
    congr 1
    exact Subtype.ext (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers_spec (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) (a : S.presheaf.stalk w) (hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom a) ∈ P.R) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc a) = P.η ⟨_, hm⟩ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegersFun_eq M P w hc a hm

end

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.isLocalHom_stalkToIntegers {S : Scheme.{u}} [IsIntegral S] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (w : S) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point w)) : IsLocalHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hn
  have hnu := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_nonUnitsIn M hn
  have hlt := ((hc.2 _ hnu.1).2).2 hnu.2
  have hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom a) ∈ P.R := hc.1 hnu.1
  have e1 : P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M w a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers M P w hc a) := by
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.pointValuation_eq P hm).trans ?_
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.stalkToIntegers_spec M P w hc a hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normC_algebraMap Vp P.dist]
  rw [e1, ← NNReal.coe_one, NNReal.coe_lt_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.normO_lt_one_iff Vp P.dist] at hlt
  exact hlt ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.specMap_fromSpecStalk_eq {S : Scheme.{u}} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) {y y' : S} (hy : y = y')
    (σ : S.presheaf.stalk y ⟶ CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))
    (σ' : S.presheaf.stalk y' ⟶ CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))
    (h : ∀ (U : S.Opens) (hU : y ∈ U) (s : Γ(S, U)),
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (σ.hom ((S.presheaf.germ U y hU).hom s)) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (σ'.hom ((S.presheaf.germ U y' (hy ▸ hU)).hom s))) :
    Spec.map σ ≫ S.fromSpecStalk y = Spec.map σ' ≫ S.fromSpecStalk y' := by
  subst hy
  congr 2
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  ext s
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective P (h U hU s)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint {S : Scheme.{u}} [IsIntegral S] (x : S) (U : S.Opens) (hx : x ∈ U) (s : Γ(S, U)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom s) =
      (S.presheaf.germ U (genericPoint S) (((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr
        ⟨x, trivial, hx⟩)).hom s := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField, ← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.StalksToIntegers
