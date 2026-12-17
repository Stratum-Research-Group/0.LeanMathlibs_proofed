import Foliation.AllRanks.Global.Stages.TwistedChartLemmas
import Foliation.AllRanks.Global.Stages.EtaleLocalOnSource

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages

universe u

theorem etaleDescendsAlongEtale : EtaleDescendsAlongEtale.{u} := by
  intro k E _ _ _ A C D hAfg hCfg hAC hCD P PP hP hPP hover hAt
  obtain ⟨_, g, hgD, hgPP, hAD1⟩ := hAt
  refine ⟨hAC, ?_⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hgPP ⟨0, PP.zero_mem, rfl⟩
  have hDD1 : D ≤ awayE D g := subalgebra_le_awayE D g
  obtain ⟨hCD', hCDet⟩ := hCD
  have hCD1 : C ≤ awayE D g := hCD'.trans hDD1
  have hCD1et : EtaleBaseChange.IsEtaleInclusion hCD1 := EtaleBaseChange.isEtaleInclusion_trans hCD' hDD1 hCDet (EtaleBaseChange.isEtaleInclusion_le_subalgebraAway D g hgD hg0)
  obtain ⟨hAD1', hAD1et⟩ := hAD1
  letI iAC : Algebra A C := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  letI iCD : Algebra C (awayE D g) := (Subalgebra.inclusion hCD1).toRingHom.toAlgebra
  letI iAD : Algebra A (awayE D g) := (Subalgebra.inclusion hAD1').toRingHom.toAlgebra
  haveI : IsScalarTower A C (awayE D g) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale C (awayE D g) := hCD1et
  haveI : Algebra.Etale A (awayE D g) := hAD1et
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hCfg
  haveI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType A C := Algebra.FiniteType.of_restrictScalars_finiteType k A C
  haveI : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI := hP
  obtain ⟨Q1, hQ1, hQ1c⟩ := exists_prime_awayE hgD hg0 PP hPP hgPP
  haveI := hQ1
  have key : ∀ x : C, x ∈ P ↔ Subalgebra.inclusion hCD' x ∈ PP := by
    intro x
    constructor
    · intro hx
      have hm : (x : E) ∈ idealSet PP ∩ (C : Set E) := by rw [hover]; exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hm.1
      have hyx' : y = Subalgebra.inclusion hCD' x := Subtype.ext hyx
      rw [← hyx']; exact hy
    · intro hx
      have hm : (x : E) ∈ idealSet P := by rw [← hover]; exact ⟨⟨_, hx, rfl⟩, x.2⟩
      obtain ⟨y, hy, hyx⟩ := hm
      have hyx' : y = x := Subtype.ext hyx
      rw [← hyx']; exact hy
  haveI hlies : Q1.LiesOver P := by
    refine ⟨?_⟩
    ext x
    show x ∈ P ↔ x ∈ Ideal.comap (algebraMap C (awayE D g)) Q1
    rw [Ideal.mem_comap, key x, ← hQ1c, Ideal.mem_comap]
    rfl
  obtain ⟨f, hfP, hfet⟩ := exists_etale_away_of_descent (A := A) (C := C) (D := awayE D g) P Q1
  have hf0 : (f : E) ≠ 0 := by
    intro h
    apply hfP
    have : f = 0 := Subtype.ext h
    rw [this]; exact P.zero_mem
  refine ⟨(f : E), f.2, ?_, ?_⟩
  · rintro ⟨y, hy, hyf⟩
    have : y = f := Subtype.ext hyf
    exact hfP (this ▸ hy)
  · have hCC1 : C ≤ awayE C (f : E) := subalgebra_le_awayE C (f : E)
    refine ⟨hAC.trans hCC1, ?_⟩
    letI iCC1 : Algebra C (awayE C (f : E)) := (Subalgebra.inclusion hCC1).toRingHom.toAlgebra
    letI iAC1 : Algebra A (awayE C (f : E)) := (Subalgebra.inclusion (hAC.trans hCC1)).toRingHom.toAlgebra
    haveI : IsScalarTower A C (awayE C (f : E)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI hloc : IsLocalization.Away f (awayE C (f : E)) := awayE_isLocalization_away C f f.2 hf0
    let e : Localization.Away f ≃ₐ[C] awayE C (f : E) :=
      IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (awayE C (f : E))
    exact Algebra.Etale.of_equiv (e.restrictScalars A)

end Foliation.AllRanks.Global.Stages
