import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.Curves.LocalToGlobal.RegularLocalAndHenselizationFacts
import Foliation.Curves.LocalToGlobal.HenselisationOfNormalDomain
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
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

theorem _root_.Foliation.CodimOne.CurvesInputs.henselianLocalRing_of_ringEquiv {R R' : Type*} [CommRing R] [CommRing R'] [HenselianLocalRing R] (e : R ≃+* R') :
    HenselianLocalRing R' := by
  have : Nontrivial R' := e.injective.nontrivial
  have : IsLocalRing R' := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine ⟨fun f hf a0 h1 h2 => ?_⟩
  have hmem : ∀ x : R', x ∈ maximalIdeal R' ↔ e.symm x ∈ maximalIdeal R := by
    intro x
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    constructor
    · intro hx hu; exact hx (by simpa using hu.map e)
    · intro hx hu; exact hx (hu.map e.symm)
  set g := f.map (e.symm : R' →+* R) with hg
  have hgm : g.Monic := hf.map _
  have hev : ∀ (P : Polynomial R') (x : R'), (P.map (e.symm : R' →+* R)).eval (e.symm x) = e.symm (P.eval x) := by
    intro P x
    rw [eval_map]
    have := hom_eval₂ P (RingHom.id R') (e.symm : R' →+* R) x
    rw [RingHom.comp_id] at this
    exact this.symm
  have h1' : g.eval (e.symm a0) ∈ maximalIdeal R := by rw [hg, hev]; exact (hmem _).1 h1
  have h2' : IsUnit (g.derivative.eval (e.symm a0)) := by
    rw [hg, derivative_map, hev]; exact h2.map e.symm
  obtain ⟨b, hb, hbsub⟩ := HenselianLocalRing.is_henselian g hgm (e.symm a0) h1' h2'
  refine ⟨e b, ?_, ?_⟩
  · have : e.symm (f.eval (e b)) = 0 := by
      rw [← hev, RingEquiv.symm_apply_apply]; exact hb
    simpa using congrArg e this
  · rw [hmem, _root_.map_sub, RingEquiv.symm_apply_apply]; exact hbsub

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem isHenselizationAt_adjoin_henselizationIn_of_isStdRg (hS : S.IsStandardRings) (hEx : ExistsHenselizationOfNormalLocalDomain.{u}) {C : Set E}
    (hC : C ⊆ S.valuationRingPreimage) (hN : IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) (adjoin_le_Oc_of_subset_of_isStdRg hS hC))) :
    IsHenselizationAt (Algebra.adjoin k C) (henselizationIn S.strictHenselization S.positiveValuationSet C) S.positiveValuationSet := by
  have hB0 := adjoin_le_Oc_of_subset_of_isStdRg hS hC
  obtain ⟨hCA, hAOc, hAH⟩ := henselizationIn_isHenselianLocalAt_of_subset_Oc_of_isStdRg hS hC
  have hAO : henselizationIn S.strictHenselization S.positiveValuationSet C ≤ S.strictHenselization := hAOc.trans (oc_le_strictHensel_of_isStdRg hS)
  have hAD := isLocalInNormBall_of_isHenselianLocalAt_of_isStdRg hS hAO hAH
  have hClA : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0 ≤ henselizationIn S.strictHenselization S.positiveValuationSet C := localizationAtPw_adjoin_le_henselizationIn_of_isStdRg hS hC
  have hClD := isLocalInNormBall_localizationAtPw_of_isStdRg hS hB0
  letI instCl : IsLocalRing (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) := isLocalRing_of_isLocalInNormBall_of_isStdRg hS hClD
  haveI : CharZero k := hS.charZero
  haveI : IsIntegrallyClosed (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) := hN
  obtain ⟨Hh, instH, algH, hH, hdom, halg, hinj, -⟩ := hEx k (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0)
  obtain ⟨hHhens, hHloc, hHuniv⟩ := hH
  obtain ⟨instA, hmaxA⟩ := hAH

  let incClA : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0 →+* henselizationIn S.strictHenselization S.positiveValuationSet C :=
    { toFun := fun z => ⟨z, hClA z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI algClA : Algebra (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) (henselizationIn S.strictHenselization S.positiveValuationSet C) := incClA.toAlgebra
  have hlocClA : IsLocalHom (algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) (henselizationIn S.strictHenselization S.positiveValuationSet C)) := by
    refine ⟨fun z hu => ?_⟩
    rw [isUnit_iff_norm_ev_eq_one_of_isStdRg hS hAD] at hu
    exact (isUnit_iff_norm_ev_eq_one_of_isStdRg hS hClD z).2 hu
  obtain ⟨φ0, hφ0loc, -⟩ := @hHuniv (henselizationIn S.strictHenselization S.positiveValuationSet C) _ instA algClA hlocClA
  have hφ0c : ∀ c : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0,
      ((φ0 (algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) Hh c) : henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = c := by
    intro c; rw [AlgHom.commutes]; rfl

  have hφinj : Function.Injective φ0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hne := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker (φ0 : Hh →+* henselizationIn S.strictHenselization S.positiveValuationSet C))
      hx0 (by rw [RingHom.mem_ker]; exact hx) (halg.isAlgebraic x)
    apply hne
    rw [eq_bot_iff]
    intro c hc
    rw [Ideal.mem_comap, RingHom.mem_ker] at hc
    have h1 := congrArg (fun y : henselizationIn S.strictHenselization S.positiveValuationSet C => (y : E)) hc
    rw [show ((φ0 : Hh →+* henselizationIn S.strictHenselization S.positiveValuationSet C) (algebraMap _ Hh c) : henselizationIn S.strictHenselization S.positiveValuationSet C) =
      φ0 (algebraMap _ Hh c) from rfl, hφ0c, ZeroMemClass.coe_zero] at h1
    rw [Ideal.mem_bot]; exact Subtype.ext h1

  let A' : Subalgebra k E :=
    { carrier := {y | ∃ x : Hh, ((φ0 x : henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = y}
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
  have hA'A : A' ≤ henselizationIn S.strictHenselization S.positiveValuationSet C := by
    rintro _ ⟨x, rfl⟩; exact (φ0 x).2
  have hφunit : ∀ x : Hh, IsUnit (φ0 x) → IsUnit x := fun x hu => hφ0loc.map_nonunit x hu
  have hA'D : IsLocalInNormBall S A' := by
    refine ⟨hA'A.trans hAOc, ?_⟩
    rintro _ ⟨x, rfl⟩ h1
    have hu : IsUnit (φ0 x) := (isUnit_iff_norm_ev_eq_one_of_isStdRg hS hAD _).2 h1
    obtain ⟨v, hv⟩ := (hφunit x hu).exists_right_inv
    refine ⟨v, ?_⟩
    have e1 := congrArg (fun y : Hh => ((φ0 y : henselizationIn S.strictHenselization S.positiveValuationSet C) : E)) hv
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
  haveI instA' : HenselianLocalRing A' := CodimOne.CurvesInputs.henselianLocalRing_of_ringEquiv (RingEquiv.ofBijective fA' hfA'bij)
  have hA'H : IsHenselianLocalAt A' S.positiveValuationSet := by
    refine ⟨instA', fun h => ?_⟩
    rw [@mem_maximalIdeal A' _ instA'.toIsLocalRing h, mem_nonunits_iff, isUnit_iff_norm_ev_eq_one_of_isStdRg hS hA'D]
    exact ⟨fun hne => lt_of_le_of_ne (hA'D.norm_ev_le_one_of_isStdRg hS h.2) hne, fun hlt => hlt.ne⟩
  have hCA' : C ⊆ A' := by
    intro c hc
    have hcB : c ∈ Algebra.adjoin k C := Algebra.subset_adjoin hc
    show ∃ x : Hh, ((φ0 x : henselizationIn S.strictHenselization S.positiveValuationSet C) : E) = c
    exact ⟨algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) Hh ⟨c, le_localizationAtPw_of_isStdRg hS hB0 hcB⟩, hφ0c _⟩
  have hAA' : henselizationIn S.strictHenselization S.positiveValuationSet C ≤ A' := sInf_le ⟨hA'A.trans hAO, hCA', hA'H⟩
  have hφsurj : Function.Surjective φ0 := by
    intro a
    obtain ⟨x, hx⟩ := hAA' a.2
    exact ⟨x, Subtype.ext hx⟩
  let eR : Hh ≃+* henselizationIn S.strictHenselization S.positiveValuationSet C := RingEquiv.ofBijective (φ0 : Hh →+* henselizationIn S.strictHenselization S.positiveValuationSet C) ⟨hφinj, hφsurj⟩
  have heR : ∀ x, eR x = φ0 x := fun _ => rfl
  have heRc : ∀ c : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0,
      eR.symm (algebraMap _ (henselizationIn S.strictHenselization S.positiveValuationSet C) c) = algebraMap _ Hh c := by
    intro c
    rw [RingEquiv.symm_apply_eq, heR, AlgHom.commutes]

  refine ⟨Algebra.adjoin_le hCA, ⟨instA, hmaxA⟩, ?_⟩
  intro B _ instB _ χ hχ
  letI algB0 := (toLocalizationAtPw_of_isStdRg hS hB0).toAlgebra
  haveI hloc := isLocalization_localizationAtPw_of_isStdRg hS hB0
  have χunits : ∀ y : notMemPwSubmonoid_of_isStdRg hS hB0, IsUnit ((χ : Algebra.adjoin k C →+* B) y) := fun y => (hχ y).2 y.2
  let χ' : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0 →+* B := IsLocalization.lift (M := notMemPwSubmonoid_of_isStdRg hS hB0) χunits
  have hχ' : ∀ x : Algebra.adjoin k C, χ' (toLocalizationAtPw_of_isStdRg hS hB0 x) = χ x := fun x =>
    IsLocalization.lift_eq (M := notMemPwSubmonoid_of_isStdRg hS hB0) χunits x
  letI algClB : Algebra (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) B := χ'.toAlgebra
  have hlocB : IsLocalHom (algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) B) := by
    refine ⟨fun z hu => ?_⟩
    by_contra hz
    have hzlt : ‖S.residueEval z‖ < 1 := by
      have := (isUnit_iff_norm_ev_eq_one_of_isStdRg hS hClD z).not.1 hz
      exact lt_of_le_of_ne (hClD.norm_ev_le_one_of_isStdRg hS z.2) this
    obtain ⟨a, ha, b, hb, hbP, hzab⟩ := z.2
    have hzb : z * toLocalizationAtPw_of_isStdRg hS hB0 ⟨b, hb⟩ = toLocalizationAtPw_of_isStdRg hS hB0 ⟨a, ha⟩ := by
      apply Subtype.ext
      show (z : E) * b = a
      rw [hzab, div_mul_cancel₀ _ (ne_zero_of_not_mem_Pw_of_isStdRg hS hbP)]
    have haP : ‖S.residueEval a‖ < 1 := by
      have hO := oc_le_strictHensel_of_isStdRg hS
      have e1 : a = (z : E) * b := by rw [hzab, div_mul_cancel₀ _ (ne_zero_of_not_mem_Pw_of_isStdRg hS hbP)]
      rw [e1, hS.residueEval_mul _ (hO (hClD.1 z.2)) _ (hO (hB0 hb)), norm_mul, norm_ev_eq_one_of_not_mem_Pw_of_isStdRg hS (hB0 hb) hbP,
        mul_one]
      exact hzlt
    have hχa := (hχ ⟨a, ha⟩).1 haP
    have := congrArg χ' hzb
    rw [_root_.map_mul, hχ', hχ'] at this
    have hua : IsUnit (χ ⟨a, ha⟩) := by
      rw [← this]; exact hu.mul ((hχ ⟨b, hb⟩).2 hbP)
    exact (mem_maximalIdeal _).1 hχa hua
  obtain ⟨ψh, hψhloc, hψhuniq⟩ := @hHuniv B _ instB algClB hlocB
  have hψhc : ∀ c : localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0, ψh (algebraMap _ Hh c) = χ' c := fun c => by
    rw [AlgHom.commutes]; rfl
  have hcoe : ∀ r : k, algebraMap k (henselizationIn S.strictHenselization S.positiveValuationSet C) r =
      algebraMap (localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0) (henselizationIn S.strictHenselization S.positiveValuationSet C)
        (toLocalizationAtPw_of_isStdRg hS hB0 (algebraMap k (Algebra.adjoin k C) r)) := fun r => rfl
  let ψ : henselizationIn S.strictHenselization S.positiveValuationSet C →ₐ[k] B :=
    { toRingHom := (ψh : Hh →+* B).comp eR.symm.toRingHom
      commutes' := by
        intro r
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, RingHom.coe_coe]
        rw [hcoe, heRc, hψhc, hχ', AlgHom.commutes] }
  have hψ : ∀ a, ψ a = ψh (eR.symm a) := fun _ => rfl
  refine ⟨ψ, ⟨fun h hP => ?_, fun s h hsh => ?_⟩, fun ψ2 hψ2 => ?_⟩
  · rw [hψ]
    apply (mem_maximalIdeal _).2
    intro hu
    have hux := hψhloc.map_nonunit _ hu
    have hh : IsUnit h := by
      have := hux.map eR; rwa [RingEquiv.apply_symm_apply] at this
    rw [isUnit_iff_norm_ev_eq_one_of_isStdRg hS hAD] at hh
    have hP' : ‖S.residueEval h‖ < 1 := hP
    rw [hh] at hP'
    exact lt_irrefl _ hP'
  · have hh : h = algebraMap _ (henselizationIn S.strictHenselization S.positiveValuationSet C) (toLocalizationAtPw_of_isStdRg hS hB0 s) := Subtype.ext hsh.symm
    rw [hψ, hh, heRc, hψhc, hχ']
  · obtain ⟨hloc2, hext2⟩ := hψ2
    have hagree : (ψ2 : henselizationIn S.strictHenselization S.positiveValuationSet C →+* B).comp incClA = χ' := by
      apply IsLocalization.ringHom_ext (notMemPwSubmonoid_of_isStdRg hS hB0)
      ext x
      show ψ2 (incClA (toLocalizationAtPw_of_isStdRg hS hB0 x)) = χ' (toLocalizationAtPw_of_isStdRg hS hB0 x)
      rw [hχ']
      exact hext2 x _ rfl
    let ψ2' : Hh →ₐ[localizationAtPw_of_isStdRg hS (Algebra.adjoin k C) hB0] B :=
      { toRingHom := (ψ2 : henselizationIn S.strictHenselization S.positiveValuationSet C →+* B).comp (φ0 : Hh →+* henselizationIn S.strictHenselization S.positiveValuationSet C)
        commutes' := by
          intro c
          simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
            MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
          rw [AlgHom.commutes]
          exact DFunLike.congr_fun hagree c }
    have hloc2' : IsLocalHom (ψ2' : Hh →+* B) := by
      refine ⟨fun x hu => ?_⟩
      by_contra hx
      have hφx : ¬ IsUnit (φ0 x) := by
        intro h'; apply hx
        have := h'.map eR.symm
        rwa [show eR.symm (φ0 x) = x from (RingEquiv.symm_apply_eq _).2 rfl] at this
      have hlt : ‖S.residueEval (φ0 x)‖ < 1 := by
        have := (isUnit_iff_norm_ev_eq_one_of_isStdRg hS hAD _).not.1 hφx
        exact lt_of_le_of_ne (hAD.norm_ev_le_one_of_isStdRg hS (φ0 x).2) this
      exact (mem_maximalIdeal _).1 (hloc2 (φ0 x) hlt) hu
    have := hψhuniq ψ2' hloc2'
    ext a
    have ha : a = φ0 (eR.symm a) := (RingEquiv.apply_symm_apply eR a).symm
    rw [hψ, ← this, ha]
    show ψ2 (φ0 (eR.symm a)) = ψ2 (φ0 (eR.symm (φ0 (eR.symm a))))
    rw [← heR, RingEquiv.symm_apply_apply]
    rfl

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
