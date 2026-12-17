import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.LocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedPrincipality
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.isRegularLocalRing_localization_of_stalks {V : Scheme.{u}} (hreg : ∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)) (U : V.affineOpens)
    (P : Ideal Γ(V, U.1)) [P.IsPrime] : IsRegularLocalRing (Localization.AtPrime P) := by
  let R : Type u := Γ(V, U.1)
  let c : Spec (CommRingCat.of R) ⟶ V := U.2.fromSpec
  have : IsOpenImmersion c := U.2.isOpenImmersion_fromSpec
  let y : Spec (CommRingCat.of R) := ⟨P, inferInstance⟩
  have := hreg (c.base y)
  have : IsIso (c.stalkMap y) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 y
  let e1 := (asIso (c.stalkMap y)).commRingCatIsoToRingEquiv
  let k : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  let e2 := (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime P)
    ((Spec (CommRingCat.of R)).presheaf.stalk y)).toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv (e1.trans e2.symm)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.effectiveCartierOfIntegralClosurePowEq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.EffectiveCartierOfIntegralClosurePowEq.{u} := by
  intro V hreg I J D hD hJ hEq x
  obtain ⟨U, f, hxU, hf, hJU⟩ := hJ x
  have hregR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.isRegularLocalRing_localization_of_stalks hreg U
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (I.ideal U ^ D) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (Ideal.span {f}) := by
    have h1 := congrArg (fun K : V.IdealSheafData => K.ideal U) hEq
    simpa only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal, hJU, pow_one] using h1
  have hle : I.ideal U ^ D ≤ Ideal.span {f} := fun y hy => by
    have h1 : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (Ideal.span {f}) := hU ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _ hy
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_span_of_isIntegralOverIdeal_of_regular (fun P _ => hregR P) hf ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).mp h1)
  have hf1 : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (I.ideal U ^ D) := hU ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _ (Ideal.mem_span_singleton_self f)
  have hfmem : f ∈ I.ideal U ^ D := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_of_isIntegralOverIdeal_of_le_span hf hle ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).mp hf1)
  have hID : I.ideal U ^ D = Ideal.span {f} :=
    le_antisymm hle (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfmem)
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  let P : Ideal Γ(V, U.1) :=
    Ideal.comap (V.presheaf.germ U.1 x hxU).hom (IsLocalRing.maximalIdeal (V.presheaf.stalk x))
  have : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨a, ha, c, hc, r, hr, hac⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.exists_mul_eq_mul_of_pow_eq_span hf hID P
  have hxr : x ∈ V.basicOpen r := by
    rw [Scheme.mem_basicOpen V r x hxU]
    by_contra hnu
    exact hr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have inst := U.2.isLocalization_basicOpen r
  have e : (V.presheaf.map (homOfLE (V.basicOpen_le r)).op).hom = algebraMap _ _ := rfl
  obtain ⟨hmap, hnzd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.map_eq_span_of_away (R' := Γ(V, V.basicOpen r)) (r := r) hf hID ha hc hac
  refine ⟨V.affineBasicOpen r, algebraMap Γ(V, U.1) Γ(V, V.basicOpen r) a, hxr, hnzd, ?_⟩
  have h2 := I.map_ideal_basicOpen U r
  rw [e] at h2
  rw [← h2]
  exact hmap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_towerNorm (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerLastIdealNormEq.{u} p) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.UntiltIdealNormIntegralClosurePow.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_integralClosure p hN hV hA _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.effectiveCartierOfIntegralClosurePowEq

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedPrincipality
