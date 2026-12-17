import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.Curves.LocalToGlobal.EssEtaleBaseChange
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM

set_option linter.style.haveILetI false

universe u

open Polynomial IsLocalRing

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

noncomputable abbrev algebraLocalizedAdjoinHensIn (hS : S.IsStandardRings) {C : Set E} (hC : C ⊆ S.valuationRingPreimage) :
    Algebra (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) (adjoin_le_Oc_of_subset_of_isStdRg hS hC)) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) :=
  (Subalgebra.inclusion (localizationAtPw_adjoin_le_henselizationIn_of_isStdRg hS hC)).toRingHom.toAlgebra

theorem henselizationIn_localIndEtale_of_existsHenselizationOfNormalLocalDomain (hS : S.IsStandardRings) (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) {C : Set E} (hC : C ⊆ S.valuationRingPreimage)
    (hN : IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) (adjoin_le_Oc_of_subset_of_isStdRg hS hC))) :
    @Algebra.LocalIndEtale (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) (adjoin_le_Oc_of_subset_of_isStdRg hS hC)) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) _ _
      (algebraLocalizedAdjoinHensIn hS hC) := by
  have hB0 := adjoin_le_Oc_of_subset_of_isStdRg hS hC
  obtain ⟨hCA, hAOc, hAH⟩ := henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS hC
  have hAO : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ≤ S.strictHenselization := hAOc.trans (oc_le_strictHensel_of_isStdRg hS)
  have hAD := isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg hS hAO hAH
  have hClA : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0 ≤ Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := localizationAtPw_adjoin_le_henselizationIn_of_isStdRg hS hC
  have hClD := isLocalInNormBall_localizationAtPw_of_isStdRg hS hB0
  letI instCl : IsLocalRing (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) := isLocalRing_of_isLocalInNormBall_of_isStdRg hS hClD
  haveI : CharZero k := hS.charZero
  haveI : IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) := hN
  obtain ⟨Hh, instH, algH, hH, hdom, halg, hinj, hInd⟩ := hEx k (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0)
  obtain ⟨hHhens, hHloc, hHuniv⟩ := hH
  obtain ⟨instA, hmaxA⟩ := hAH
  letI algClA : Algebra (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) := algebraLocalizedAdjoinHensIn hS hC
  have hlocClA : IsLocalHom (algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C)) := by
    refine ⟨fun z hu => ?_⟩
    rw [isUnit_iff_norm_ev_eq_one_of_isStdRg hS hAD] at hu
    exact (isUnit_iff_norm_ev_eq_one_of_isStdRg hS hClD z).2 hu
  obtain ⟨φ0, hφ0loc, -⟩ := @hHuniv (Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) _ instA algClA hlocClA
  have hφ0c : ∀ c : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0,
      ((φ0 (algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) Hh c) : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = c := by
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
        refine ⟨algebraMap _ Hh (algebraMap k (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) r), ?_⟩
        rw [hφ0c]; rfl }
  have hA'A : A' ≤ Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C := by
    rintro _ ⟨x, rfl⟩; exact (φ0 x).2
  have hφunit : ∀ x : Hh, IsUnit (φ0 x) → IsUnit x := fun x hu => hφ0loc.map_nonunit x hu
  have hA'D : IsLocalInNormBall S A' := by
    refine ⟨hA'A.trans hAOc, ?_⟩
    rintro _ ⟨x, rfl⟩ h1
    have hu : IsUnit (φ0 x) := (isUnit_iff_norm_ev_eq_one_of_isStdRg hS hAD _).2 h1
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
  haveI instA' : HenselianLocalRing A' := henselianLocalRing_of_ringEquiv (RingEquiv.ofBijective fA' hfA'bij)
  have hA'H : Curves.LocalToGlobal.IsHenselianLocalAt A' S.positiveValuationSet := by
    refine ⟨instA', fun h => ?_⟩
    rw [@mem_maximalIdeal A' _ instA'.toIsLocalRing h, mem_nonunits_iff, isUnit_iff_norm_ev_eq_one_of_isStdRg hS hA'D]
    exact ⟨fun hne => lt_of_le_of_ne (hA'D.norm_ev_le_one_of_isStdRg hS h.2) hne, fun hlt => hlt.ne⟩
  have hCA' : C ⊆ A' := by
    intro c hc
    have hcB : c ∈ Algebra.adjoin k C := Algebra.subset_adjoin hc
    show ∃ x : Hh, ((φ0 x : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = c
    exact ⟨algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) Hh ⟨c, le_localizationAtPw_of_isStdRg hS hB0 hcB⟩, hφ0c _⟩
  have hAA' : Curves.LocalToGlobal.henselizationIn S.strictHenselization S.positiveValuationSet C ≤ A' := sInf_le ⟨hA'A.trans hAO, hCA', hA'H⟩
  have hφsurj : Function.Surjective φ0 := by
    intro a
    obtain ⟨x, hx⟩ := hAA' a.2
    exact ⟨x, Subtype.ext hx⟩
  exact Curves.LocalToGlobal.localIndEtale_of_algEquiv hInd (AlgEquiv.ofBijective φ0 ⟨hφinj, hφsurj⟩)

end Foliation.CodimOne.CurvesInputs
