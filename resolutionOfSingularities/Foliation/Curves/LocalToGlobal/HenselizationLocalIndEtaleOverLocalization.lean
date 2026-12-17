import Foliation.Curves.LocalToGlobal.HenselisationInStrictHenselisation
import Foliation.Curves.LocalToGlobal.EssEtaleBaseChange
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

set_option linter.style.haveILetI false

universe u

open Polynomial IsLocalRing

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

noncomputable abbrev _root_.Foliation.Curves.LocalToGlobal.algebraLocalizationToHenselization (hS : S.IsStandard) {C : Set E} (hC : C ⊆ S.valuationRingPreimage) :
    Algebra (localizationAtPw hS (Algebra.adjoin k C) (adjoin_le_Oc hS hC)) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) :=
  (Subalgebra.inclusion (localizationAtPw_adjoin_le_henselizationIn hS hC)).toRingHom.toAlgebra

theorem _root_.Foliation.Curves.LocalToGlobal.henselizationIn_localIndEtale_localizationAtPw (hS : S.IsStandard) (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) {C : Set E} (hC : C ⊆ S.valuationRingPreimage)
    (hN : IsIntegrallyClosed (localizationAtPw hS (Algebra.adjoin k C) (adjoin_le_Oc hS hC))) :
    @Algebra.LocalIndEtale (localizationAtPw hS (Algebra.adjoin k C) (adjoin_le_Oc hS hC)) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) _ _
      (Curves.LocalToGlobal.algebraLocalizationToHenselization hS hC) := by
  have hB0 := adjoin_le_Oc hS hC
  obtain ⟨hCA, hAOc, hAH⟩ := subset_henselizationIn_le_Oc_isHenselianLocalAt hS hC
  have hAO : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ≤ S.strictHenselization := hAOc.trans (Curves.LocalToGlobal.StrictHenselianSetting.Oc_le_Osh hS)
  have hAD := isLocalInUnitBall_of_isHenselianLocalAt hS hAO hAH
  have hClA : localizationAtPw hS (Algebra.adjoin k C) hB0 ≤ Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := localizationAtPw_adjoin_le_henselizationIn hS hC
  have hClD := isLocalInUnitBall_localizationAtPw hS hB0
  letI instCl : IsLocalRing (localizationAtPw hS (Algebra.adjoin k C) hB0) := isLocalRing_of_isLocalInUnitBall hS hClD
  haveI : CharZero k := hS.charZero
  haveI : IsIntegrallyClosed (localizationAtPw hS (Algebra.adjoin k C) hB0) := hN
  obtain ⟨Hh, instH, algH, hH, hdom, halg, hinj, hInd⟩ := hEx k (localizationAtPw hS (Algebra.adjoin k C) hB0)
  obtain ⟨hHhens, hHloc, hHuniv⟩ := hH
  obtain ⟨instA, hmaxA⟩ := hAH
  letI algClA : Algebra (localizationAtPw hS (Algebra.adjoin k C) hB0) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) := Curves.LocalToGlobal.algebraLocalizationToHenselization hS hC
  have hlocClA : IsLocalHom (algebraMap (localizationAtPw hS (Algebra.adjoin k C) hB0) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C)) := by
    refine ⟨fun z hu => ?_⟩
    rw [isUnit_iff_norm_ev_eq_one hS hAD] at hu
    exact (isUnit_iff_norm_ev_eq_one hS hClD z).2 hu
  obtain ⟨φ0, hφ0loc, -⟩ := @hHuniv (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) _ instA algClA hlocClA
  have hφ0c : ∀ c : localizationAtPw hS (Algebra.adjoin k C) hB0,
      ((φ0 (algebraMap (localizationAtPw hS (Algebra.adjoin k C) hB0) Hh c) : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = c := by
    intro c; rw [AlgHom.commutes]; rfl

  have hφinj : Function.Injective φ0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hne := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker (φ0 : Hh →+* Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C))
      hx0 (by rw [RingHom.mem_ker]; exact hx) (halg.isAlgebraic x)
    apply hne
    rw [eq_bot_iff]
    intro c hc
    rw [Ideal.mem_comap, RingHom.mem_ker] at hc
    have h1 := congrArg (fun y : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C => (y : E)) hc
    rw [show ((φ0 : Hh →+* Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) (algebraMap _ Hh c) : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) =
      φ0 (algebraMap _ Hh c) from rfl, hφ0c, ZeroMemClass.coe_zero] at h1
    rw [Ideal.mem_bot]; exact Subtype.ext h1

  let A' : Subalgebra k E :=
    { carrier := {y | ∃ x : Hh, ((φ0 x : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = y}
      mul_mem' := by
        rintro _ _ ⟨x1, rfl⟩ ⟨x2, rfl⟩
        exact ⟨x1 * x2, by rw [_root_.map_mul, Subalgebra.coe_mul]⟩
      add_mem' := by
        rintro _ _ ⟨x1, rfl⟩ ⟨x2, rfl⟩
        exact ⟨x1 + x2, by rw [_root_.map_add, Subalgebra.coe_add]⟩
      algebraMap_mem' := by
        intro r
        refine ⟨algebraMap _ Hh (algebraMap k (localizationAtPw hS (Algebra.adjoin k C) hB0) r), ?_⟩
        rw [hφ0c]; rfl }
  have hA'A : A' ≤ Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := by
    rintro _ ⟨x, rfl⟩; exact (φ0 x).2
  have hφunit : ∀ x : Hh, IsUnit (φ0 x) → IsUnit x := fun x hu => hφ0loc.map_nonunit x hu
  have hA'D : IsLocalInUnitBall S A' := by
    refine ⟨hA'A.trans hAOc, ?_⟩
    rintro _ ⟨x, rfl⟩ h1
    have hu : IsUnit (φ0 x) := (isUnit_iff_norm_ev_eq_one hS hAD _).2 h1
    obtain ⟨v, hv⟩ := (hφunit x hu).exists_right_inv
    refine ⟨v, ?_⟩
    have e1 := congrArg (fun y : Hh => ((φ0 y : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E)) hv
    simp only [_root_.map_mul, _root_.map_one, Subalgebra.coe_mul, Subalgebra.coe_one] at e1
    exact (inv_eq_of_mul_eq_one_right e1).symm
  let fA' : Hh →+* A' :=
    { toFun := fun x => ⟨(φ0 x : E), x, rfl⟩
      map_one' := Subtype.ext (by simp only [_root_.map_one, Subalgebra.coe_one])
      map_mul' := fun _ _ => Subtype.ext (by simp only [_root_.map_mul, Subalgebra.coe_mul])
      map_zero' := Subtype.ext (by simp only [_root_.map_zero, ZeroMemClass.coe_zero])
      map_add' := fun _ _ => Subtype.ext (by simp only [_root_.map_add, Subalgebra.coe_add]) }
  have hfA'bij : Function.Bijective fA' := by
    refine ⟨fun x y h => hφinj (Subtype.ext ?_), fun y => ?_⟩
    · exact congrArg (fun z : A' => (z : E)) h
    · obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩
  haveI instA' : HenselianLocalRing A' := Curves.LocalToGlobal.henselianLocalRing_of_ringEquiv (RingEquiv.ofBijective fA' hfA'bij)
  have hA'H : Curves.LocalToGlobal.IsHenselianLocalAt A' S.positiveValuationSet := by
    refine ⟨instA', fun h => ?_⟩
    rw [@mem_maximalIdeal A' _ instA'.toIsLocalRing h, mem_nonunits_iff, isUnit_iff_norm_ev_eq_one hS hA'D]
    exact ⟨fun hne => lt_of_le_of_ne (hA'D.norm_ev_le_one hS h.2) hne, fun hlt => hlt.ne⟩
  have hCA' : C ⊆ A' := by
    intro c hc
    have hcB : c ∈ Algebra.adjoin k C := Algebra.subset_adjoin hc
    show ∃ x : Hh, ((φ0 x : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = c
    exact ⟨algebraMap (localizationAtPw hS (Algebra.adjoin k C) hB0) Hh ⟨c, le_localizationAtPw hS hB0 hcB⟩, hφ0c _⟩
  have hAA' : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ≤ A' := sInf_le ⟨hA'A.trans hAO, hCA', hA'H⟩
  have hφsurj : Function.Surjective φ0 := by
    intro a
    obtain ⟨x, hx⟩ := hAA' a.2
    exact ⟨x, Subtype.ext hx⟩
  exact Curves.LocalToGlobal.localIndEtale_of_algEquiv hInd (AlgEquiv.ofBijective φ0 ⟨hφinj, hφsurj⟩)

end Foliation.CodimOne.CurvesInputs
