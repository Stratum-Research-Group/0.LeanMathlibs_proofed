import Desingularization.SemistableReduction.GoodModels.NormalizedBlowupModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.NormalizationIntegrallyClosed

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NormalizationFinite
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableModelConstruction Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel

set_option linter.style.haveILetI false

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
  {S V : Scheme.{u}} [IsIntegral S] [IsIntegral V] (M : ValuedFunctionFieldModel S vk K) (M' : ValuedFunctionFieldModel V vk K) (ν : V ⟶ S)

theorem genericPoint_mem_preimage (hgen : ν.base (genericPoint V) = genericPoint S) {U : S.Opens} (hne : genericPoint S ∈ U) :
    genericPoint V ∈ ν ⁻¹ᵁ U := by
  show ν.base (genericPoint V) ∈ U
  rw [hgen]; exact hne

omit [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] in
theorem eval_stalkMap (hc : IsCompatibleModels M M' ν) (x' : V) (a : S.presheaf.stalk (ν.base x')) :
    stalkToField M' x' ((ν.stalkMap x').hom a) = stalkToField M (ν.base x') a := hc x' a

theorem sectionMap_app (hgen : ν.base (genericPoint V) = genericPoint S) (hc : IsCompatibleModels M M' ν) {U : S.Opens}
    (hne : genericPoint S ∈ U) (m : Γ(S, U)) :
    sectionsToField M' (genericPoint_mem_preimage ν hgen hne) ((ν.app U).hom m) = sectionsToField M hne m := by
  have hx : ν.base (genericPoint V) ∈ U := genericPoint_mem_preimage ν hgen hne
  have h1 := stalkToField_germ M' (genericPoint_mem_preimage ν hgen hne) ((ν.app U).hom m)
  have h2 : (ν.stalkMap (genericPoint V)).hom ((S.presheaf.germ U (ν.base (genericPoint V)) hx).hom m) =
      (V.presheaf.germ (ν ⁻¹ᵁ U) (genericPoint V) hx).hom ((ν.app U).hom m) :=
    Scheme.Hom.germ_stalkMap_apply ν U (genericPoint V) hx m
  rw [← h1, ← h2, eval_stalkMap M M' ν hc]
  exact stalkToField_germ M hx m

theorem isIntegral_sectionMap_preimage (hgen : ν.base (genericPoint V) = genericPoint S) (hc : IsCompatibleModels M M' ν) [IsFinite ν] {U : S.Opens}
    (hne : genericPoint S ∈ U) (hU : IsAffineOpen U) (b : Γ(V, ν ⁻¹ᵁ U)) :
    letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) (sectionsToField M' (genericPoint_mem_preimage ν hgen hne) b) := by
  letI := (sectionsToField M hne).toAlgebra
  letI : Algebra Γ(S, U) Γ(V, ν ⁻¹ᵁ U) := (ν.app U).hom.toAlgebra
  have hfin : (ν.app U).hom.Finite := IsFinite.finite_app ν U hU
  have : Module.Finite Γ(S, U) Γ(V, ν ⁻¹ᵁ U) := hfin
  have hb : IsIntegral Γ(S, U) b := Algebra.IsIntegral.isIntegral b
  let e : Γ(V, ν ⁻¹ᵁ U) →ₐ[Γ(S, U)] K :=
    { sectionsToField M' (genericPoint_mem_preimage ν hgen hne) with commutes' := fun m => sectionMap_app M M' ν hgen hc hne m }
  exact hb.map e

theorem isIntegrallyClosed_sections {W : V.Opens} (hW : IsAffineOpen W) (hne : genericPoint V ∈ W)
    (hV : ∀ x ∈ W, IsIntegrallyClosed (M'.stalkSubalgebra x)) : IsIntegrallyClosed Γ(V, W) := by
  have : Nonempty W := ⟨⟨_, hne⟩⟩
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
  let y : PrimeSpectrum Γ(V, W) := ⟨p, hpm.isPrime⟩
  have hy : hW.fromSpec y ∈ W := by
    have : hW.fromSpec y ∈ Set.range hW.fromSpec := ⟨y, rfl⟩
    rwa [hW.range_fromSpec] at this
  letI : Algebra Γ(V, W) (V.presheaf.stalk (hW.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨_, hy⟩
  have hloc' := hW.isLocalization_stalk' y hy
  have : IsIntegrallyClosed (V.presheaf.stalk (hW.fromSpec y)) := (isIntegrallyClosed_stalk_iff_stalkSubalgebra M' _).2 (hV _ hy)
  have hloc2 : IsLocalization p.primeCompl (V.presheaf.stalk (hW.fromSpec y)) := hloc'
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (V.presheaf.stalk (hW.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

theorem exists_sectionMap_preimage_eq_of_isIntegral (hgen : ν.base (genericPoint V) = genericPoint S) (hc : IsCompatibleModels M M' ν) [IsFinite ν]
    (hnor : ∀ v : V, IsIntegrallyClosed (V.presheaf.stalk v)) {U : S.Opens} (hne : genericPoint S ∈ U)
    (hU : IsAffineOpen U) (z : K) (hz : letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) z) :
    ∃ b, sectionsToField M' (genericPoint_mem_preimage ν hgen hne) b = z := by
  letI := (sectionsToField M hne).toAlgebra
  have hW : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage ν
  have hic : IsIntegrallyClosed Γ(V, ν ⁻¹ᵁ U) :=
    isIntegrallyClosed_sections M' hW (genericPoint_mem_preimage ν hgen hne) (fun x _ => (isIntegrallyClosed_stalk_iff_stalkSubalgebra M' x).1 (hnor x))
  letI := (sectionsToField M' (genericPoint_mem_preimage ν hgen hne)).toAlgebra
  letI : Algebra Γ(S, U) Γ(V, ν ⁻¹ᵁ U) := (ν.app U).hom.toAlgebra
  have : IsScalarTower Γ(S, U) Γ(V, ν ⁻¹ᵁ U) K :=
    IsScalarTower.of_algebraMap_eq fun m => (sectionMap_app M M' ν hgen hc hne m).symm
  have hfr := isFractionRing_sectionsToField M' (genericPoint_mem_preimage ν hgen hne) hW
  have hz' : IsIntegral Γ(V, ν ⁻¹ᵁ U) z := hz.tower_top
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hz'
  exact ⟨b, hb⟩

theorem dominates_point (hc : IsCompatibleModels M M' ν) (x' : V) : Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (ν.base x')) := by
  constructor
  · intro y hy
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hy
    rw [← eval_stalkMap M M' ν hc x' a]
    exact stalkToField_mem_stalkSubalgebra _ _
  · rintro y ⟨hy, hnu⟩
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hy
    rw [← eval_stalkMap M M' ν hc x' a]
    refine ⟨stalkToField_mem_stalkSubalgebra _ _, fun h => hnu ?_⟩
    rw [isUnitIn_stalkToField_iff] at h ⊢
    exact isUnit_of_map_unit (ν.stalkMap x').hom a h

theorem exists_isUnit_germ_mul_eq_of_isIntegral (hgen : ν.base (genericPoint V) = genericPoint S) (hc : IsCompatibleModels M M' ν) [IsFinite ν]
    (hnor : ∀ v : V, IsIntegrallyClosed (V.presheaf.stalk v)) {x : S} {U : S.Opens} (hU : IsAffineOpen U)
    (hx : x ∈ U) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) :
    ∃ m : Γ(S, U), IsUnit ((S.presheaf.germ U x hx).hom m) ∧
      ∃ b : Γ(V, ν ⁻¹ᵁ U), sectionsToField M (genericPoint_mem_of_mem hx) m * z = sectionsToField M' (genericPoint_mem_preimage ν hgen (genericPoint_mem_of_mem hx)) b := by
  letI : Algebra Γ(S, U) (S.presheaf.stalk x) := (S.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  letI : Algebra (S.presheaf.stalk x) K := (stalkToField M x).toAlgebra
  letI : Algebra Γ(S, U) K := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk x) K :=
    IsScalarTower.of_algebraMap_eq fun a => (stalkToField_germ M hx a).symm
  letI : Algebra (S.presheaf.stalk x) (M.stalkSubalgebra x) := (stalkEquivImage M x).toRingHom.toAlgebra
  have : IsScalarTower (S.presheaf.stalk x) (M.stalkSubalgebra x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (S.presheaf.stalk x) (M.stalkSubalgebra x) := ⟨fun y => by
    obtain ⟨a, rfl⟩ := (stalkEquivImage M x).surjective y
    exact isIntegral_algebraMap⟩
  have hz' : IsIntegral (S.presheaf.stalk x) z := isIntegral_trans z hz
  obtain ⟨⟨m, hm⟩, hmz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z hz'
  obtain ⟨b, hb⟩ := exists_sectionMap_preimage_eq_of_isIntegral M M' ν hgen hc hnor (genericPoint_mem_of_mem hx) hU _ hmz
  refine ⟨m, (IsLocalization.AtPrime.isUnit_to_map_iff _ _ m).2 hm, b, ?_⟩
  rw [hb]
  rfl

theorem isUnit_point_sectionMap_of_isUnit_germ (hc : IsCompatibleModels M M' ν) {x' : V} {U : S.Opens}
    (hx' : ν.base x' ∈ U) (m : Γ(S, U)) (hm : IsUnit ((S.presheaf.germ U (ν.base x') hx').hom m)) :
    IsUnitIn (M'.stalkSubalgebra x') (sectionsToField M (genericPoint_mem_of_mem hx') m) := by
  have : sectionsToField M (genericPoint_mem_of_mem hx') m = stalkToField M' x' ((ν.stalkMap x').hom ((S.presheaf.germ U (ν.base x') hx').hom m)) := by
    rw [eval_stalkMap M M' ν hc, stalkToField_germ]
  rw [this, isUnitIn_stalkToField_iff]
  exact hm.map _

theorem isIntegral_point_of_isIntegral_sections {x : S} {U : S.Opens} (hx : x ∈ U) (w : K)
    (hw : letI := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra; IsIntegral Γ(S, U) w) : IsIntegral (M.stalkSubalgebra x) w := by
  letI := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra
  letI : Algebra Γ(S, U) (M.stalkSubalgebra x) := ((sectionsToField M (genericPoint_mem_of_mem hx)).codRestrict (M.stalkSubalgebra x).toSubring fun a => by
    rw [← stalkToField_germ M hx a]; exact stalkToField_mem_stalkSubalgebra M _).toAlgebra
  have : IsScalarTower Γ(S, U) (M.stalkSubalgebra x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hw.tower_top

theorem sectionMap_mem_point {x' : V} {W : V.Opens} (hx' : x' ∈ W) (b : Γ(V, W)) : sectionsToField M' (genericPoint_mem_of_mem hx') b ∈ M'.stalkSubalgebra x' := by
  rw [← stalkToField_germ M' hx']; exact stalkToField_mem_stalkSubalgebra _ _

theorem point_mem_spec_normalization (hgen : ν.base (genericPoint V) = genericPoint S) (hc : IsCompatibleModels M M' ν) [IsFinite ν]
    (hnor : ∀ v : V, IsIntegrallyClosed (V.presheaf.stalk v)) (x' : V) :
    M'.stalkSubalgebra x' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (M.stalkSubalgebra (ν.base x'))) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ν.base x')) isOpen_univ
  have hW : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage ν
  have hx' : x' ∈ ν ⁻¹ᵁ U := hxU
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff]
  refine ⟨isLocalSubalgebra_stalkSubalgebra _ x', ⟨fun z hz => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨m, hm, b, hb⟩ := exists_isUnit_germ_mul_eq_of_isIntegral M M' ν hgen hc hnor hU hxU z (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 hz)
    have hu := isUnit_point_sectionMap_of_isUnit_germ M M' ν hc hxU m hm
    have hz' : z = sectionsToField M' (genericPoint_mem_of_mem hx') b * (sectionsToField M (genericPoint_mem_of_mem hxU) m)⁻¹ := by
      rw [show sectionsToField M' (genericPoint_mem_of_mem hx') b = sectionsToField M' (genericPoint_mem_preimage ν hgen (genericPoint_mem_of_mem hxU)) b from rfl, ← hb,
        mul_comm (sectionsToField M _ m) z, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
    rw [hz']
    exact mul_mem (sectionMap_mem_point M' hx' b) hu.2.2
  · obtain ⟨c, rfl⟩ := (mem_stalkSubalgebra_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := exists_mul_germ_isUnit_eq_germ hW hx' c
    have hu : IsUnitIn (M'.stalkSubalgebra x') (sectionsToField M' (genericPoint_mem_of_mem hx') t) := by
      rw [← stalkToField_germ M' hx']; exact (isUnitIn_stalkToField_iff _ _).2 ht
    refine ⟨sectionsToField M' (genericPoint_mem_of_mem hx') b, ?_, sectionsToField M' (genericPoint_mem_of_mem hx') t, ?_, hu, ?_⟩
    · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (isIntegral_point_of_isIntegral_sections M hxU _ (isIntegral_sectionMap_preimage M M' ν hgen hc (genericPoint_mem_of_mem hxU) hU b))
    · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (isIntegral_point_of_isIntegral_sections M hxU _ (isIntegral_sectionMap_preimage M M' ν hgen hc (genericPoint_mem_of_mem hxU) hU t))
    · have h2 := congrArg (stalkToField M' x') hct
      rw [map_mul, stalkToField_germ, stalkToField_germ] at h2
      rw [← h2, mul_div_cancel_right₀ _ hu.2.1]

theorem exists_point_eq_of_mem_normalization (hgen : ν.base (genericPoint V) = genericPoint S) (hc : IsCompatibleModels M M' ν) [IsFinite ν]
    (hnor : ∀ v : V, IsIntegrallyClosed (V.presheaf.stalk v)) (R' : Subalgebra vk.integer K)
    (hR' : R' ∈ normalizationSpace M.stalkSpace) : ∃ x', M'.stalkSubalgebra x' = R' := by
  obtain ⟨_, ⟨x, rfl⟩, hsp, hdom⟩ := hR'
  obtain ⟨hloc, hle, hfrac⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hsp
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hne := genericPoint_mem_of_mem hxU
  have hW : IsAffineOpen (ν ⁻¹ᵁ U) := hU.preimage ν
  have : IsLocalRing R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hloc
  have hBR : ∀ b : Γ(V, ν ⁻¹ᵁ U), sectionsToField M' (genericPoint_mem_preimage ν hgen hne) b ∈ R' := fun b =>
    hle (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (isIntegral_point_of_isIntegral_sections M hxU _ (isIntegral_sectionMap_preimage M M' ν hgen hc hne hU b)))
  let ψ : Γ(V, ν ⁻¹ᵁ U) →+* R' := (sectionsToField M' (genericPoint_mem_preimage ν hgen hne)).codRestrict R'.toSubring hBR
  let p : PrimeSpectrum Γ(V, ν ⁻¹ᵁ U) := ⟨Ideal.comap ψ (IsLocalRing.maximalIdeal R'), inferInstance⟩
  have hx' : hW.fromSpec p ∈ ν ⁻¹ᵁ U := by
    have : hW.fromSpec p ∈ Set.range hW.fromSpec := ⟨p, rfl⟩
    rwa [hW.range_fromSpec] at this
  letI : Algebra Γ(V, ν ⁻¹ᵁ U) (V.presheaf.stalk (hW.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨_, hx'⟩
  have hloc' := hW.isLocalization_stalk' p hx'
  have hunit : ∀ t : Γ(V, ν ⁻¹ᵁ U),
      IsUnit ((V.presheaf.germ _ _ hx').hom t) ↔ IsUnitIn R' (sectionsToField M' (genericPoint_mem_preimage ν hgen hne) t) := by
    intro t
    rw [show IsUnit ((V.presheaf.germ _ _ hx').hom t) ↔ _ from
      @IsLocalization.AtPrime.isUnit_to_map_iff _ _ _ _ _ p.asIdeal _ hloc' t]
    rw [show IsUnitIn R' (sectionsToField M' (genericPoint_mem_preimage ν hgen hne) t) ↔ IsUnit (ψ t) from Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff (ψ t)]
    show ¬ (ψ t ∈ IsLocalRing.maximalIdeal R') ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine ⟨hW.fromSpec p, le_antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨c, rfl⟩ := (mem_stalkSubalgebra_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := exists_mul_germ_isUnit_eq_germ hW hx' c
    have hu := (hunit t).1 ht
    have h2 := congrArg (stalkToField M' _) hct
    rw [map_mul, stalkToField_germ, stalkToField_germ] at h2
    rw [eq_div_of_mul_eq hu.2.1 h2, div_eq_mul_inv]
    exact mul_mem (hBR b) hu.2.2
  · obtain ⟨c, hc', d, hd, hud, rfl⟩ := hfrac y hy
    obtain ⟨m1, hm1, b1, hb1⟩ := exists_isUnit_germ_mul_eq_of_isIntegral M M' ν hgen hc hnor hU hxU c (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 hc')
    obtain ⟨m2, hm2, b2, hb2⟩ := exists_isUnit_germ_mul_eq_of_isIntegral M M' ν hgen hc hnor hU hxU d (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 hd)
    have hu1 : IsUnitIn (M.stalkSubalgebra x) (sectionsToField M hne m1) := by rw [← stalkToField_germ M hxU]; exact (isUnitIn_stalkToField_iff _ _).2 hm1
    have hu2 : IsUnitIn (M.stalkSubalgebra x) (sectionsToField M hne m2) := by rw [← stalkToField_germ M hxU]; exact (isUnitIn_stalkToField_iff _ _).2 hm2
    set t := b2 * (ν.app U).hom m1
    set n := b1 * (ν.app U).hom m2
    have ht : sectionsToField M' (genericPoint_mem_preimage ν hgen hne) t = sectionsToField M hne m2 * d * sectionsToField M hne m1 := by
      rw [map_mul, sectionMap_app M M' ν hgen hc, ← hb2]
    have hn : sectionsToField M' (genericPoint_mem_preimage ν hgen hne) n = sectionsToField M hne m1 * c * sectionsToField M hne m2 := by
      rw [map_mul, sectionMap_app M M' ν hgen hc, ← hb1]
    have htu : IsUnitIn R' (sectionsToField M' (genericPoint_mem_preimage ν hgen hne) t) := by
      rw [ht]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hdom.1 hu2) hud)
        (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hdom.1 hu1)
    have htu' : IsUnitIn (M'.stalkSubalgebra (hW.fromSpec p)) (sectionsToField M' (genericPoint_mem_preimage ν hgen hne) t) := by
      rw [← stalkToField_germ M' hx']
      exact (isUnitIn_stalkToField_iff _ _).2 ((hunit t).2 htu)
    have hcd : c / d = sectionsToField M' (genericPoint_mem_preimage ν hgen hne) n * (sectionsToField M' (genericPoint_mem_preimage ν hgen hne) t)⁻¹ := by
      rw [hn, ht, ← div_eq_mul_inv]
      have h1 := hu1.2.1
      have h2 := hu2.2.1
      have h3 := hud.2.1
      field_simp
    rw [hcd]
    exact mul_mem (sectionMap_mem_point M' hx' n) htu'.2.2

end

theorem finite_normalization : BlowupModelSpaceOfFiniteNormal.{u} := by
  intro k _ vk _ Ks _ _ W' V' _ _ MW ν U hU _ _ hfin hnor
  have hgen := Desingularization.SemistableReduction.BlowupModels.DominatingModel.base_genericPoint ν U hU
  have hc : IsCompatibleModels MW.toValuedFunctionFieldModel (Desingularization.SemistableReduction.BlowupModels.DominatingModel.birationalModel MW ν U hU).toValuedFunctionFieldModel ν := Desingularization.SemistableReduction.BlowupModels.DominatingModel.isCompatible_birationalModel MW ν U hU
  ext R'
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨ν.base v, rfl⟩, point_mem_spec_normalization MW.toValuedFunctionFieldModel _ ν hgen hc hnor v, dominates_point MW.toValuedFunctionFieldModel _ ν hc v⟩
  · intro hR'
    exact exists_point_eq_of_mem_normalization MW.toValuedFunctionFieldModel _ ν hgen hc hnor R' hR'

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NormalizationFinite
