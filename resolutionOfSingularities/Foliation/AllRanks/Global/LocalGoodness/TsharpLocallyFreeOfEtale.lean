import Foliation.AllRanks.Global.LocalGoodness.EtaleBaseChangeTsharp
import Foliation.AllRanks.Global.LocalGoodness.FreeLocusDescent
import Foliation.AllRanks.Global.LocalGoodness.LogTangentFreeLocally
import Foliation.AllRanks.Global.FieldCriterion.TsharpModuleFinite

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.LocalGoodness

open Compat.Torification TensorProduct InvariantIdeals

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

theorem tsharp_free_away_of_isEtaleOver [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C Cc : Subalgebra k E) (P : Set E) (hC : C.FG)
    (hKC : K ≤ fractionFieldIn C) (hP : P ⊆ C) (het : IsEtaleOver C Cc)
    (hproj : Module.Projective Cc (foliationLogDerivations K F Cc P)) (Q : Ideal Cc) (hQ : Q.IsPrime) :
    ∃ g : C, (∀ hg : (g : E) ∈ Cc, (⟨g, hg⟩ : Cc) ∉ Q) ∧
      Module.Free (awayIn C (g : E)) (foliationLogDerivations K F (awayIn C (g : E)) P) ∧
      Module.Finite (awayIn C (g : E)) (foliationLogDerivations K F (awayIn C (g : E)) P) := by
  classical
  obtain ⟨h, he⟩ := het
  letI : Algebra C Cc := (Subalgebra.inclusion h).toRingHom.toAlgebra
  letI : Module C (foliationLogDerivations K F Cc P) := Module.compHom (foliationLogDerivations K F Cc P) (algebraMap C Cc)
  haveI : IsScalarTower C Cc (foliationLogDerivations K F Cc P) := ⟨fun c c' t => by
    show (c • c') • t = algebraMap C Cc c • (c' • t)
    rw [_root_.Algebra.smul_def, mul_smul]⟩
  haveI : Algebra.Etale C Cc := he
  haveI : Module.Flat C Cc := inferInstance
  obtain ⟨f, hf⟩ := tsharp_isBaseChange_of_etale K hK F C Cc P hC hKC hP h he
  haveI hfinC : Module.Finite C (foliationLogDerivations K F C P) := FieldCriterion.tsharp_moduleFinite K F C hC P
  haveI : Module.Finite Cc (foliationLogDerivations K F Cc P) := Module.Finite.equiv hf.equiv
  haveI : Module.Flat Cc (foliationLogDerivations K F Cc P) := inferInstance
  have hQfree : (⟨Q, hQ⟩ : PrimeSpectrum Cc) ∈ Module.freeLocus Cc (foliationLogDerivations K F Cc P) := by
    rw [Module.freeLocus_eq_univ]; trivial
  have hpfree := mem_freeLocus_comap_of_isBaseChange f hf _ hQfree
  set p : Ideal C := Q.comap (algebraMap C Cc) with hp
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hC
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  haveI : Module.Finite C (logDerivationExtensionSubmodule K F C P) := Module.Finite.equiv (restrictLinearEquiv K hK F C P hKC).symm
  haveI : Module.FinitePresentation C (logDerivationExtensionSubmodule K F C P) := Module.finitePresentation_of_finite C _
  have hinj : ∀ a : C, a ∉ p → algebraMap C C a ≠ 0 := by
    intro a ha h0
    apply ha
    have : a = 0 := h0
    rw [this]; exact p.zero_mem
  have hfl : ∀ P' : PrimeSpectrum C, P'.asIdeal.comap (algebraMap C C) = p →
      P' ∈ Module.freeLocus C (logDerivationExtensionSubmodule K F C P) := by
    intro P' hP'
    rw [Module.freeLocus_congr (restrictLinearEquiv K hK F C P hKC)]
    have : P' = PrimeSpectrum.comap (algebraMap C Cc) ⟨Q, hQ⟩ := by
      ext1
      have e := hP'
      rw [Algebra.algebraMap_self, Ideal.comap_id] at e
      exact e
    rw [this]; exact hpfree
  obtain ⟨g, hgp, hfree, hrank⟩ :=
    FieldCriterion.exists_free_away_of_primesOver (A := C) (B := C) (logDerivationExtensionSubmodule K F C P) p hinj hfl
  have hg0 : (g : E) ≠ 0 := fun h0 => hinj g hgp (Subtype.ext h0)
  have hgC : (g : E) ∈ C := g.2
  have hb : algebraMap C C g = (⟨(g : E), hgC⟩ : C) := rfl
  haveI := isLocalization_awayIn C hgC hg0
  haveI := isLocalizedModule_tsharpInclusionAway K F C hC hgC hg0 hP
  rw [hb] at hfree
  haveI := hfree
  haveI : Module.Finite (Localization.Away (⟨(g : E), hgC⟩ : C))
      (LocalizedModule.Away (⟨(g : E), hgC⟩ : C) (logDerivationExtensionSubmodule K F C P)) := inferInstance
  obtain ⟨hfr, -⟩ := free_of_localizedModule_away (Rₛ := awayIn C (g : E)) (⟨(g : E), hgC⟩ : C)
    (tsharpInclusionAway K F C hgC hg0 hP)
  have hKg : K ≤ fractionFieldIn (awayIn C (g : E)) := le_fractionFieldIn_awayIn K hKC hgC
  refine ⟨g, fun hg hgQ => hgp ?_, Module.Free.of_equiv (restrictLinearEquiv K hK F (awayIn C (g : E)) P hKg),
    FieldCriterion.tsharp_moduleFinite K F _ (awayIn_fg C hC _) P⟩
  show algebraMap C Cc g ∈ Q
  exact hgQ

end Foliation.AllRanks.Global.LocalGoodness
