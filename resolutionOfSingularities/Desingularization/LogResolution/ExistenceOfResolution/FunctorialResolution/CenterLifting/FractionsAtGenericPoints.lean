import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftsToOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.StalksToIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAtGenericPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain (R : Type u) [CommRing R] [IsDomain R] : Spec (CommRingCat.of R) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPoint_mem_basicOpen_iff {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] {S : Scheme.{u}}
    (h : Spec (CommRingCat.of R) ⟶ S) (U : S.Opens)
    (hU : h.base (IsLocalRing.closedPoint (CommRingCat.of R)) ∈ U) (s : Γ(S, U)) :
    h.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain R) ∈ S.basicOpen s ↔ (Scheme.stalkClosedPointTo h).hom ((S.presheaf.germ U _ hU).hom s) ≠ 0 := by
  have htop : h ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem h hU
  have e1 : h.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain R) ∈ S.basicOpen s ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain R ∈ h ⁻¹ᵁ S.basicOpen s := Iff.rfl
  rw [e1, Scheme.preimage_basicOpen]
  set r := ((Spec (CommRingCat.of R)).presheaf.map (eqToHom htop.symm).op).hom ((h.app U).hom s) with hr
  have e2 : (Spec (CommRingCat.of R)).basicOpen ((h.app U).hom s) = (Spec (CommRingCat.of R)).basicOpen r := by
    rw [hr, Scheme.basicOpen_res_eq]
  have hx : (Scheme.stalkClosedPointTo h).hom ((S.presheaf.germ U _ hU).hom s) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom r := by
    have k := Scheme.germ_stalkClosedPointTo h U hU
    have k2 := congrArg (fun φ => (CommRingCat.Hom.hom φ) s) k
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
      eqToIso.hom] at k2
    exact k2
  have e3 : r = (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom r) := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
  rw [e2, e3, basicOpen_eq_of_affine, hx]
  change _ ∉ (⊥ : Ideal R) ↔ _
  rw [Submodule.mem_bot]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalk_fraction {S : Scheme.{u}} {U0 : S.Opens} (hU0 : IsAffineOpen U0) {x : S} (hx : x ∈ U0)
    (t : S.presheaf.stalk x) : ∃ a c : Γ(S, U0), IsUnit ((S.presheaf.germ U0 x hx).hom c) ∧
      t * (S.presheaf.germ U0 x hx).hom c = (S.presheaf.germ U0 x hx).hom a := by
  let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨x, hx⟩
  have hL := hU0.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, c⟩, rfl⟩ := IsLocalization.mk'_surjective (hU0.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl t
  refine ⟨a, c, IsLocalization.map_units _ c, ?_⟩
  exact IsLocalization.mk'_spec _ a c

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) {U : S.Opens} {x y : S}
    (hx : x ∈ U) (hy : y ∈ U) (s : Γ(S, U)) :
    M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom s)) = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((S.presheaf.germ U y hy).hom s)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq_genericPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.valuationRing_dominates_genericPoint {S : Scheme.{u}} [IsIntegral S] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hdom : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}))
    (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ S) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt M P h) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates P.R (M.point (h.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain (WittVector p O ⧸ Ideal.span {P.ξ})))) := by
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  set x0 := h.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) with hx0def
  set x := h.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain (WittVector p O ⧸ Ideal.span {P.ξ})) with hxdef
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hx0, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x0) isOpen_univ
  have hsp : x ⤳ x0 :=
    (IsLocalRing.specializes_closedPoint (R := WittVector p O ⧸ Ideal.span {P.ξ}) _).map h.continuous
  have hx : x ∈ U0 := hsp.mem_open U0.isOpen hx0
  have val : ∀ s : Γ(S, U0), ∃ hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U0 x hx).hom s)) ∈ P.R,
      P.η ⟨_, hm⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)
        ((Scheme.stalkClosedPointTo h).hom ((S.presheaf.germ U0 x0 hx0).hom s)) := by
    intro s
    obtain ⟨hm, he⟩ := hD ((S.presheaf.germ U0 x0 hx0).hom s)
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq M hx hx0 s
    exact ⟨e ▸ hm, (congrArg P.η (Subtype.ext e)).trans he⟩
  have unit_iff : ∀ s : Γ(S, U0), IsUnit ((S.presheaf.germ U0 x hx).hom s) ↔
      (Scheme.stalkClosedPointTo h).hom ((S.presheaf.germ U0 x0 hx0).hom s) ≠ 0 := by
    intro s
    rw [← Scheme.mem_basicOpen S s x hx]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPoint_mem_basicOpen_iff h U0 hx0 s
  have key : ∀ t : S.presheaf.stalk x, ∃ hmt : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x t ∈ P.R,
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x t) → IsUnit t) := by
    intro t
    obtain ⟨a, c, hcu, htc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.exists_stalk_fraction hU0 hx t
    obtain ⟨hma, ea⟩ := val a
    obtain ⟨hmc, ec⟩ := val c
    have hne : P.η ⟨_, hmc⟩ ≠ 0 := by
      rw [ec]
      intro h0
      exact (unit_iff c).mp hcu ((map_eq_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective P)).mp h0)
    have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U0 x hx).hom c))) := by
      by_contra hn; exact hne ((P.ker _).mpr hn)
    have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x t = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U0 x hx).hom a)) *
        (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U0 x hx).hom c)))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hU.2.1]
      change _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x t * _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x _
      rw [← map_mul, htc]
    have hmt : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x t ∈ P.R := by rw [heq]; exact P.R.mul_mem hma hU.2.2
    refine ⟨hmt, fun hU' => ?_⟩
    have hηt : P.η ⟨_, hmt⟩ ≠ 0 := fun h0 => ((P.ker _).mp h0) hU'
    have hprod : (⟨M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ U0 x hx).hom a)), hma⟩ : P.R) =
        ⟨_, hmt⟩ * ⟨_, hmc⟩ := by
      apply Subtype.ext
      change _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x t * _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkToField M x _
      rw [← map_mul, htc]; rfl
    have hηa : P.η ⟨_, hma⟩ ≠ 0 := by
      rw [hprod, map_mul]; exact mul_ne_zero hηt hne
    have hau : IsUnit ((S.presheaf.germ U0 x hx).hom a) := by
      rw [unit_iff a]
      intro h0
      apply hηa
      rw [ea, h0, map_zero]
    have : t = (S.presheaf.germ U0 x hx).hom a * hcu.unit⁻¹ := by
      rw [← htc, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]
    exact hau.mul (Units.isUnit _)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨t, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.mem_point_iff M).mp hz
    exact (key t).1
  · obtain ⟨t, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.mem_point_iff M).mp hz.1
    obtain ⟨hmt, hu⟩ := key t
    exact ⟨hmt, fun hU' => hz.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isUnitIn_stalkToField M (hu hU'))⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAt {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ S) : Prop :=
  ∀ m ∈ P.R, ∃ a c : S.presheaf.stalk (h.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))),
    (Scheme.stalkClosedPointTo h).hom c ≠ 0 ∧ m * M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom c) = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominates_valuationRing_genericPoint {S : Scheme.{u}} [IsIntegral S] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hdom : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}))
    (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ S) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt M P h) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAt M P h) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M.point (h.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain (WittVector p O ⧸ Ideal.span {P.ξ})))) P.R := by
  have : IsLocalRing (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) :=
    inferInstanceAs (IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}))
  set x0 := h.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))) with hx0def
  set x := h.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPointOfDomain (WittVector p O ⧸ Ideal.span {P.ξ})) with hxdef
  have hsp : x ⤳ x0 :=
    (IsLocalRing.specializes_closedPoint (R := WittVector p O ⧸ Ideal.span {P.ξ}) _).map h.continuous
  have key : ∀ m (hm : m ∈ P.R), m ∈ M.point x ∧ (P.η ⟨m, hm⟩ = 0 → m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (M.point x)) := by
    intro m hm
    obtain ⟨a, c, hc0, hmac⟩ := hF m hm
    obtain ⟨Ua, hxa, sa, rfl⟩ := S.presheaf.exists_germ_eq a
    obtain ⟨Uc', hxc, sc, rfl⟩ := S.presheaf.exists_germ_eq c
    have hxa' : x ∈ Ua := hsp.mem_open Ua.isOpen hxa
    have hxc' : x ∈ Uc' := hsp.mem_open Uc'.isOpen hxc
    have hcu : IsUnit ((S.presheaf.germ Uc' x hxc').hom sc) := by
      rw [← Scheme.mem_basicOpen S sc x hxc']
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPoint_mem_basicOpen_iff h Uc' hxc sc).mpr hc0
    have hcU := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isUnitIn_stalkToField M hcu
    have ec := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq M hxc' hxc sc
    have ea := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.functionField_germ_eq M hxa' hxa sa
    have hcne : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Uc' x hxc').hom sc)) ≠ 0 := hcU.2.1
    have hmeq : m = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Ua x hxa').hom sa)) *
        (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Uc' x hxc').hom sc)))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hcne, ea, ec]; exact hmac
    have hapt : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Ua x hxa').hom sa)) ∈ M.point x :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_point M x _
    refine ⟨hmeq ▸ (M.point x).mul_mem hapt hcU.2.2, fun h0 => ?_⟩
    obtain ⟨hma, eav⟩ := hD ((S.presheaf.germ Ua x0 hxa).hom sa)
    obtain ⟨hmc, ecv⟩ := hD ((S.presheaf.germ Uc' x0 hxc).hom sc)
    have hprod : (⟨_, hma⟩ : P.R) = ⟨m, hm⟩ * ⟨_, hmc⟩ := Subtype.ext hmac.symm
    have ha0 : (Scheme.stalkClosedPointTo h).hom ((S.presheaf.germ Ua x0 hxa).hom sa) = 0 := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.algebraMap_injective P
      rw [← eav, hprod, map_mul, h0, zero_mul, map_zero]
    have han : ¬ IsUnit ((S.presheaf.germ Ua x hxa').hom sa) := by
      rw [← Scheme.mem_basicOpen S sa x hxa', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.genericPoint_mem_basicOpen_iff h Ua hxa sa]
      exact fun hne => hne ha0
    have haN := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_nonUnitsIn M han
    refine ⟨hmeq ▸ (M.point x).mul_mem hapt hcU.2.2, fun hmU => haN.2 ?_⟩
    have e3 : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Ua x hxa').hom sa)) =
        m * M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Uc' x hxc').hom sc)) := by
      rw [hmeq, mul_assoc, inv_mul_cancel₀ hcne, mul_one]
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point x) (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ Ua x hxa').hom sa)))
    rw [e3]
    refine ⟨(M.point x).mul_mem hmU.1 hcU.1, mul_ne_zero hmU.2.1 hcne, ?_⟩
    rw [mul_inv]
    exact (M.point x).mul_mem hmU.2.2 hcU.2.2
  refine ⟨fun m hm => (key m hm).1, fun m hm => (key m hm.1).2 ((P.ker _).mpr hm.2)⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAtGenericPoints
