import Foliation.AllRanks.Global.Stages.GoodnessUpEtale
import Foliation.AllRanks.Global.LocalGoodness.GoodStarEtaleDescent
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionAlongEtale
import Foliation.AllRanks.Global.LocalGoodness.ValuationSubringExtension
import Foliation.AllRanks.Global.InvariantIdeals.EtaleNeighbourhoodFibreProduct
import Foliation.AllRanks.Global.InvariantIdeals.FiniteDimensionalFoliation

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Down

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem exists_goodPP1_awayE_of_etale [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (hK : Algebra.IsAlgebraic K E)
    (X : Model k K) (π : IdealSheaf k K) (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {B Cc : Subalgebra k E}
    (hfg : B.FG) (hKB : K ≤ InvariantIdeals.fractionFieldIn B)
    (hBX : ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K B Q R)
    (hCcN : IsNormalDomE Cc) (hEt : InvariantIdeals.IsEtaleOver B Cc) (hG : goodFnOfIsGood K F X π Cc)
    (Q' : Ideal Cc) (hQ' : Q'.IsPrime) :
    ∃ h ∈ B, (∀ hh : h ∈ Cc, (⟨h, hh⟩ : Cc) ∉ Q') ∧ goodFnOfIsGood K F X π (awayE B h) := by
  classical
  have hBCc : B ≤ Cc := hEt.1
  set P : Set E := idealOnChart K X π B with hPdef
  have hPB : P ⊆ B := fun x hx => hx.1
  have hPCc : P ⊆ Cc := fun x hx => hBCc (hPB hx)
  have hfgCc : Cc.FG := fg_of_isEtaleOver hfg hEt
  have hKCc : K ≤ InvariantIdeals.fractionFieldIn Cc := hKB.trans (InvariantIdeals.fractionFieldIn_le_of_le hBCc)
  have hCcIC : IsIntegrallyClosed Cc := (InvariantIdeals.isIntegrallyClosed_iff_isIntClosedInFracE Cc).2 (isIntClosedInFracE_of_normal hCcN)

  have hGc : InvariantIdeals.IsFoliationGood K F Cc P := isGood_congr K F (spanIn_idealOnChart_eq_of_le K X π hXv hπ hBCc hBX).symm hG
  obtain ⟨⟨hfreeC, hfinC, hrkC⟩, hpg2C⟩ := hGc
  haveI := hfreeC
  have hproj : Module.Projective Cc (InvariantIdeals.foliationLogDerivations K F Cc P) := Module.Projective.of_free

  obtain ⟨gB, hgBQ, hfreeg, hfing⟩ := LocalGoodness.tsharp_free_away_of_isEtaleOver K hK F B Cc P hfg hKB hPB hEt hproj Q' hQ'

  letI : Algebra B Cc := (Subalgebra.inclusion hBCc).toRingHom.toAlgebra
  haveI : Algebra.Etale B Cc := hEt.2
  let U : Set (PrimeSpectrum B) := Set.range (PrimeSpectrum.comap (algebraMap B Cc))
  have hU : IsOpen U := by
    have hom : IsOpenMap (PrimeSpectrum.comap (algebraMap B Cc)) :=
      PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    simpa [U, Set.image_univ] using hom _ isOpen_univ
  have hqU : PrimeSpectrum.comap (algebraMap B Cc) ⟨Q', hQ'⟩ ∈ U := ⟨⟨Q', hQ'⟩, rfl⟩
  obtain ⟨_, ⟨h0, rfl⟩, hq0, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqU hU
  have hh0Q : (⟨(h0 : E), hBCc h0.2⟩ : Cc) ∉ Q' := hq0
  have hgBQ' : (⟨(gB : E), hBCc gB.2⟩ : Cc) ∉ Q' := hgBQ (hBCc gB.2)
  have hne : ∀ c : Cc, c ∉ Q' → (c : E) ≠ 0 := by
    intro c hc h0c
    apply hc
    rw [show c = 0 from Subtype.ext h0c]
    exact Q'.zero_mem
  have hgB0 : (gB : E) ≠ 0 := hne _ hgBQ'
  have hh00 : (h0 : E) ≠ 0 := hne _ hh0Q
  set h : E := (gB : E) * (h0 : E) with hhdef
  have hhB : h ∈ B := B.mul_mem gB.2 h0.2
  have hhQ : (⟨h, hBCc hhB⟩ : Cc) ∉ Q' := by
    have e : (⟨h, hBCc hhB⟩ : Cc) = ⟨(gB : E), hBCc gB.2⟩ * ⟨(h0 : E), hBCc h0.2⟩ := rfl
    rw [e]
    intro hm
    rcases hQ'.mem_or_mem hm with h1 | h1
    · exact hgBQ' h1
    · exact hh0Q h1
  have hh0' : h ≠ 0 := hne _ hhQ
  refine ⟨h, hhB, fun _ => hhQ, ?_⟩

  have hC1fg : (awayE B (gB : E)).FG := InvariantIdeals.awayIn_fg B hfg (gB : E)
  have hKC1 : K ≤ InvariantIdeals.fractionFieldIn (awayE B (gB : E)) := hKB.trans (InvariantIdeals.fractionFieldIn_le_of_le (subalgebra_le_awayE B _))
  have hPC1 : P ⊆ awayE B (gB : E) := fun x hx => subalgebra_le_awayE B _ (hPB hx)
  have hh0C1 : (h0 : E) ∈ awayE B (gB : E) := subalgebra_le_awayE B _ h0.2
  have hmul : awayE B h = awayE (awayE B (gB : E)) (h0 : E) := InitialCharts.awayE_mul_eq_awayE_awayE B gB.2 h0.2 hgB0 hh00

  have hrk1 : Module.finrank (awayE B (gB : E)) (InvariantIdeals.foliationLogDerivations K F (awayE B (gB : E)) P) = Module.finrank K F := by
    have hgCc : (gB : E) ∈ Cc := hBCc gB.2
    have hEt1 : InvariantIdeals.IsEtaleOver (awayE B (gB : E)) (awayE Cc (gB : E)) :=
      CentreLocus.isEtaleOver_awayE_awayE hEt gB.2 hgB0
    have h10 := InvariantIdeals.logDerivationsEtaleBaseChange k E K hK F (awayE B (gB : E)) (awayE Cc (gB : E)) P hC1fg hKC1 hPC1 hEt1
    have hup := (h10.2.1 _ ⟨hfreeg, hfing, rfl⟩).2.2
    have hloc := (LocalGoodness.tsharp_away_free K hK F Cc hfgCc hKCc hgCc hgB0 hPCc hfreeC).2
    rw [← hup]
    exact hloc.trans hrkC
  have hpg1 : InvariantIdeals.LogDerivationsFreeOfRank K F (awayE B h) P := by
    rw [hmul]
    obtain ⟨hf2, hr2⟩ := LocalGoodness.tsharp_away_free K hK F (awayE B (gB : E)) hC1fg hKC1 hh0C1 hh00 hPC1 hfreeg
    exact ⟨hf2, LocalGoodness.tsharp_away_finite K hK F (awayE B (gB : E)) hC1fg hKC1 hh0C1 hh00 hPC1 hfing,
      hr2.trans hrk1⟩

  have hpg2 : InvariantIdeals.LatticesInValuationSpans K F (awayE B h) P := by
    rw [LocalGoodness.latticesInValuationSpans_iff_field K F (awayE B h) P (InvariantIdeals.fractionFieldIn B) (LocalGoodness.fractionFieldIn_awayIn B hhB)]
    intro μ hμ
    haveI : Module.Finite K F := InvariantIdeals.finite_foliation_of_isDivisorial K (InvariantIdeals.fractionFieldIn B) hK hKB μ hμ.1 F
    have hμB : InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn B) B P μ :=
      ⟨hμ.1, fun x hx => hμ.2.1 x (KummerCharts.le_awayIn B h hx), hμ.2.2⟩
    refine (?_ : InvariantIdeals.foliationValuationLattice K F _ μ ⊆ InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn _ μ) (InvariantIdeals.foliationLogDerivationExtensions K F B P)).trans
      (LocalGoodness.derivationSpan_mono' (LocalGoodness.foliationLogDerivationExtensions_subset_awayIn K F B hhB hh0' hPB))

    have hk := hμ.1.1
    have hBO : B ≤ LocalGoodness.valuationSubalgebraOfIntermediateField (InvariantIdeals.fractionFieldIn B) μ hk := fun x hx => hμB.2.1 x hx
    haveI : (LocalGoodness.valuationMaximalIdeal (InvariantIdeals.fractionFieldIn B) μ hk).IsMaximal := LocalGoodness.valuationMaximalIdeal_isMaximal _ _ hk
    let p' : Ideal B := (LocalGoodness.valuationMaximalIdeal (InvariantIdeals.fractionFieldIn B) μ hk).comap (Subalgebra.inclusion hBO).toRingHom
    haveI : p'.IsPrime := Ideal.comap_isPrime _ _
    have hp'mem : ∀ b : B, b ∈ p' ↔ (b : E) ∈ InvariantIdeals.valuationMaximalIdealIn (InvariantIdeals.fractionFieldIn B) μ := fun b => Iff.rfl
    have hhnot : (⟨h, hhB⟩ : B) ∉ p' := by
      rw [hp'mem]
      rintro ⟨hfK, hpos⟩
      obtain ⟨hiK, hinv⟩ := hμ.2.1 _ (KummerCharts.inv_mem_awayIn B h)
      have hone : (⟨h, hfK⟩ : InvariantIdeals.fractionFieldIn B) * ⟨h⁻¹, hiK⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hh0')
      have hsum : μ ⟨h, hfK⟩ + μ ⟨h⁻¹, hiK⟩ = 0 := by
        rw [← AddValuation.map_mul, hone, AddValuation.map_one]
      have := lt_of_lt_of_le hpos (le_add_of_nonneg_right hinv)
      change 0 < μ ⟨h, hfK⟩ + μ ⟨h⁻¹, hiK⟩ at this
      rw [hsum] at this
      exact lt_irrefl _ this
    have hh0p : h0 ∉ p' := by
      intro hm
      apply hhnot
      have e : (⟨h, hhB⟩ : B) = gB * h0 := rfl
      rw [e]
      exact p'.mul_mem_left gB hm
    obtain ⟨Q'', hQ''⟩ := hsub (show (⟨p', inferInstance⟩ : PrimeSpectrum B) ∈
      (PrimeSpectrum.basicOpen h0 : Set (PrimeSpectrum B)) from hh0p)
    apply LocalGoodness.valuativeCondition_of_etaleCover_of_extendsAlongEtale LocalGoodness.divisorialValuationExtendsAlongEtale K hK F B Cc P hfg hKB hPB hCcIC hEt hproj hpg2C μ hμB
    refine ⟨Q''.asIdeal, Q''.2, fun a ha => ?_⟩
    have h1 : (∃ haC : a ∈ Cc, (⟨a, haC⟩ : Cc) ∈ Q''.asIdeal) ↔ (⟨a, ha⟩ : B) ∈ p' := by
      have e := congrArg PrimeSpectrum.asIdeal hQ''
      change Q''.asIdeal.comap (algebraMap B Cc) = p' at e
      rw [← e]
      constructor
      · rintro ⟨_, hq⟩; exact hq
      · intro hq; exact ⟨hBCc ha, hq⟩
    rw [h1, hp'mem]

  have hspan := spanIn_awayE_idealOnChart_eq K X π hXv hπ B hBX hhB hh0'
  exact isGood_congr K F hspan ⟨hpg1, hpg2⟩

end Down

end Foliation.AllRanks.Global.Stages
