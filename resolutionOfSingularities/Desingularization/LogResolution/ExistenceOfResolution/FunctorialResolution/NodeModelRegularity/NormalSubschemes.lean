import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.EtaleInvariantGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.StalkIdealSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

section

variable {EE XX : Scheme.{u}} (I : EE.IdealSheafData) (ι : I.subscheme ⟶ XX)
  (hst : ∀ z, IsIso (ι.stalkMap z))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.subschemeStalkEquiv (z : I.subscheme) :
    XX.presheaf.stalk (ι z) ≃+* I.subscheme.presheaf.stalk z :=
  have := hst z
  (asIso (ι.stalkMap z)).commRingCatIsoToRingEquiv

include hst

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isNormalScheme_subscheme_of_isNormalScheme (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme XX) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme I.subscheme := by
  intro z
  obtain ⟨h1, h2⟩ := hN (ι z)
  let e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.subschemeStalkEquiv I ι hst z
  have hd : IsDomain (I.subscheme.presheaf.stalk z) :=
    Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  exact ⟨hd, IsIntegrallyClosed.of_equiv e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isReduced_subscheme_of_isNormalScheme (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme XX) : IsReduced I.subscheme := by
  have hN' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isNormalScheme_subscheme_of_isNormalScheme I ι hst hN
  have : ∀ z : I.subscheme, _root_.IsReduced (I.subscheme.presheaf.stalk z) := fun z => by
    have := (hN' z).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_off_zeroLocus_of_stalk (T : Γ(EE, ⊤)) (π : XX.IdealSheafData)
    (hreg : ∀ x : XX, x ∉ (π.support : Set XX) → IsRegularLocalRing (XX.presheaf.stalk x))
    (hzero : ∀ z : I.subscheme, ι z ∈ (π.support : Set XX) ↔ I.subschemeι z ∈ EE.zeroLocus (U := ⊤) {T})
    (z : I.subscheme) (hz : I.subschemeι z ∉ EE.zeroLocus (U := ⊤) {T}) :
    IsRegularLocalRing (I.subscheme.presheaf.stalk z) := by
  have := hreg (ι z) (fun h => hz ((hzero z).1 h))
  exact IsRegularLocalRing.of_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.subschemeStalkEquiv I ι hst z)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.mem_ideal_of_mul_mem_of_stalk {EE : Scheme.{u}} (I : EE.IdealSheafData) (T : Γ(EE, ⊤))
    (hnzd : ∀ (z : I.subscheme) (s : I.subscheme.presheaf.stalk z),
      I.subscheme.presheaf.germ ⊤ z trivial (I.subschemeι.appTop T) * s = 0 → s = 0)
    (U : EE.affineOpens) (g : Γ(EE, U.1)) (hg : EE.presheaf.map (homOfLE le_top).op T * g ∈ I.ideal U) :
    g ∈ I.ideal U := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.mem_ideal_of_forall_germ_mem_stalkIdeal
  intro x hx
  by_cases hs : x ∈ (I.support : Set EE)
  · rw [← I.range_subschemeι] at hs
    obtain ⟨z, rfl⟩ := hs
    have hker := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_subschemeι_stalkMap_eq_map_germ I z U hx
    rw [← _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I _ U hx] at hker
    rw [← hker, RingHom.mem_ker]
    have h1 : (EE.presheaf.germ U.1 _ hx).hom (EE.presheaf.map (homOfLE le_top).op T * g) ∈
        RingHom.ker (I.subschemeι.stalkMap z).hom := by
      rw [hker]; exact _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.germ_mem_stalkIdeal I _ U hx hg
    rw [RingHom.mem_ker, map_mul, map_mul, TopCat.Presheaf.germ_res_apply] at h1
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.germ_pullback_global_section] at h1
    exact hnzd z _ h1
  · have htop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleInvariantGluing.stalkIdeal_eq_top_of_not_mem_support I x hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal_eq_map_germ I U x hx, ← _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I x U hx] at htop
    rw [htop]; exact Submodule.mem_top

section

variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.prime_not_isUnit_localInt : ¬ IsUnit ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  intro hu
  have h := (IsLocalization.AtPrime.to_map_mem_maximal_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p) (p : ℤ)).2
    (Ideal.mem_span_singleton_self _)
  have h' : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∈ IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by simpa using h
  exact (IsLocalRing.mem_maximalIdeal _).1 h' hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_localInt_of_isDomain (B : Type u) [CommRing B] [IsDomain B] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B]
    (hp : ((p : ℕ) : B) ≠ 0) : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B := by
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    have hp0 : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    obtain ⟨m, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
    rw [map_mul, map_pow] at ha
    have hv : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B v ≠ 0 := (v.isUnit.map _).ne_zero
    have hϖn : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B ϖ ^ n = 0 := (mul_eq_zero.1 ha).resolve_left hv
    cases n with
    | zero => simp at hϖn
    | succ n =>
      have hϖ0 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B ϖ = 0 := pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 hϖn
      cases m with
      | zero =>
        apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.prime_not_isUnit_localInt p
        rw [hw]; simp
      | succ m =>
        apply hp
        rw [← map_natCast (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B), hw, map_mul, map_pow, hϖ0]
        simp
  have : Module.IsTorsionFree (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr (Submodule.isTorsionFree_iff_torsion_eq_bot.mp this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specMap_localInt (B : Type u) [CommRing B] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B] [Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B] :
    AlgebraicGeometry.Flat (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) B))) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)]
  exact (RingHom.flat_algebraMap_iff).mpr inferInstance

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
