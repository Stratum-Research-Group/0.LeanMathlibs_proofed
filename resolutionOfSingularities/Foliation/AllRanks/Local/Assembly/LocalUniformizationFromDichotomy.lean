import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.Splitting.ConnectionLatticeStatements
import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.Slicing.Statements

universe u

namespace Foliation.AllRanks.Local.Assembly

open Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting LieAlgebroid

def FrameAndHomogeneousBasesExist : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions → ∃ ch : FrameAndBasisChoice D ρ, ch.IsAdmissible n

theorem two_le_trdeg_and_rank_pos_of_isSlicingWitness {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [Field E] [Algebra k E] {n ρ : ℕ} {D : UniformizationData k Ω E} {ch : FrameAndBasisChoice D ρ} (hch : ch.IsAdmissible n)
    {C : RationalChart D} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ} {p0 : Fin C.c}
    (h : IsSlicingWitness D C X al cg p0) : 2 ≤ n ∧ 1 ≤ ρ := by
  obtain ⟨hr, -, -, htt, -, hu, -⟩ := h
  constructor
  · have hd := hr.1.trdeg_eq
    rw [hch.isValid.1.trdeg_eq] at hd
    have hn : n = C.r + D.numBoundary + C.c + C.d := by exact_mod_cast hd
    have hc : 0 < C.c := Fin.pos p0
    have hrpos : 0 < C.r := by
      obtain ⟨-, g, -, -, hg⟩ := hch.conventions
      obtain ⟨-, -, -, -, -, -, hpos, -⟩ := hr.2.1
      obtain ⟨c, -, hc⟩ := hpos _ hg
      have h0 := (hch.isValid.1.positiveValues_mem_divisibleValueGroup _ hg).2
      by_contra hr0
      have hz : C.r = 0 := by omega
      haveI : IsEmpty (Fin C.r) := by rw [hz]; infer_instance
      rw [hc, Finset.univ_eq_empty, Finset.sum_empty] at h0
      exact lt_irrefl _ h0
    omega
  · by_contra h0
    have hz : ρ = 0 := by omega
    haveI : IsEmpty (Fin ρ) := by rw [hz]; infer_instance
    obtain ⟨c, -, hX⟩ := hch.isHomogeneousBasis.spans X htt
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hX
    exact hu.2.1 (by rw [hX]; simp)

theorem localUniformization_nonterminal_of_inputs (hP0 : ExistsUnitChartOfImageNotContinuous.{u})
    (hL4 : ResidueConnectionsFlat.{u}) (hL2 : ResidueLieAlgebroidStructure.{u}) (hL3 : PhiUltrametricAndBracketCompatible.{u}) (hL5 : ResidueDataSymmetries.{u})
    (hI : ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
      (K : IntermediateField k Ω) (F : MonomialFrame K), ExistsDegreeZeroPhiLtTau K F)
    (hII : ExistsUnitChartOfPhiLtTau.{u}) : ResolvedUnlessTerminal.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hch hS
  have key : ∀ (C : RationalChart D) (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
      IsSlicingWitness D C X al cg p0 → HasRationalGoodChart D := by
    intro C X al cg p0 h
    obtain ⟨h2, h1⟩ := two_le_trdeg_and_rank_pos_of_isSlicingWitness hch h
    obtain ⟨hr, ht, hh, htt, hR, hu, hc⟩ := h
    exact hS C X al cg p0 ⟨h2, h1, hch.isValid.1, hch.conventions, hr, hh, htt, hR, hu, hc⟩ ht
  refine ⟨fun hn => ?_, fun hIm bd hbd T₁ T₂ hT₁ hT₂ hex => ?_⟩
  · obtain ⟨C, X, al, cg, p0, h⟩ := hP0 k Ω E n ρ D hch.isValid hch.conventions hn
    exact key C X al cg p0 h
  · obtain ⟨hfin, hsym⟩ := hL5 k Ω E n ρ D ch hch hIm
    obtain ⟨hG, hχ⟩ := hsym bd hbd
    obtain ⟨-, -, -, hb, -⟩ := hL2 k Ω E n ρ D ch hch hIm
    obtain ⟨-, -, ha, hs, hanti, hbrk, hjac, -, hdeg⟩ := hb bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
    have hab := hL3.2 k Ω E n ρ D ch hch hIm bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
    obtain ⟨-, -, hfl⟩ := hL4 k Ω E n ρ D ch hch hIm bd.anchor hbd.isResidueDerivation
    obtain ⟨-, -, hf1, hf2, -⟩ := hfl bd hbd
    have hA : bd.toAlgebroid.IsLieRinehart := ⟨ha, hs, hanti, hbrk, hab, hjac⟩
    haveI := hfin
    obtain ⟨g, hgK, hg0, hlt⟩ := hI k Ω D.residueField ch.frameOfResidueField hch.isStandardFrame bd.toAlgebroid bd.firstNormalModule bd.secondNormalModule T₁ T₂ (KummerGradingGroup D) ch.basisDegreeClass hA hf1 hf2
      hT₁ hT₂ hdeg
      (fun σ hσ => by obtain ⟨S, h1, h2, -, h4⟩ := hG σ hσ; exact ⟨S, h1, h2, h4⟩)
      (fun c => by obtain ⟨S, h1, h2, h3, -⟩ := hχ c; exact ⟨S, h1, h2, h3⟩) hex
    obtain ⟨C, X, cg, p0, h⟩ := hII k Ω E n ρ D ch hch hIm bd hbd T₁ T₂ hT₁ hT₂ g hgK hg0 hlt
    exact key C X 0 cg p0 h

theorem localUniformization_of_dichotomy (hCh : FrameAndHomogeneousBasesExist.{u}) (hBr : ExistsMatrixModelOfResidueAlgebroid.{u})
    (hTL : ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
      (K : IntermediateField k Ω) (F : MonomialFrame K), FlatModuleDecomposes K F)
    (hT1 : ResolvedUnlessTerminal.{u})
    (hT : ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E],
      TerminalCase.Statement.TerminalCaseConclusion (k := k) (Ω := Ω) (E := E))
    (hS : ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω],
      SlicingLemma k Ω)
    (hAmb : RationalChartsAmbientChange.{u}) : Statement.RationalChartsExistAllDims.{u} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ k Ω E _ hc _ _ _ _ _ D hD hconv
    obtain ⟨ch, hch⟩ := hCh k Ω E n ρ D hD hconv
    have hSR : SlicingLemmaAt D n ρ := by
      intro C X al cg p0 hyp ht
      have hlt : n - 1 < n := by have := hyp.two_le_dim; omega
      have hgen : ExistsFreeStronglyGoodRationalChart k Ω (n - 1) (ρ - 1) := fun E' _ _ D' h1 h2 =>
        hAmb (n - 1) (ρ - 1) (ih (n - 1) hlt (ρ - 1)) k Ω E' D' h1 h2
      obtain ⟨C', h1, h2, -⟩ := hS k Ω n ρ hgen E D C X al cg p0 hyp ht
      exact ⟨C', h1, h2⟩
    obtain ⟨h1, h2⟩ := hT1 k Ω E n ρ D ch hch hSR
    by_cases hIm : ImageLiesInContinuous D
    · obtain ⟨-, bd, hbd, hA, hf1, hf2, hnil, -⟩ := hBr k Ω E n ρ D ch hch hIm
      obtain ⟨T₁, hT₁⟩ := hTL k Ω D.residueField ch.frameOfResidueField hch.isStandardFrame bd.toAlgebroid hA bd.secondNormalModule hf2 hnil bd.firstNormalModule hf1
      obtain ⟨T₂, hT₂⟩ := hTL k Ω D.residueField ch.frameOfResidueField hch.isStandardFrame bd.toAlgebroid hA bd.secondNormalModule hf2 hnil bd.secondNormalModule hf2
      by_cases hex : ∃ g : Fin ρ → Ω, g ≠ 0 ∧ bd.toAlgebroid.anchorOrder g < tauSeminorm ch.frameOfResidueField T₁ T₂ g
      · exact h2 hIm bd hbd T₁ T₂ hT₁ hT₂ hex
      · exact hT k Ω E n ρ D ch hc hch hIm bd hbd T₁ T₂ hT₁ hT₂
          (fun g hg => not_lt.mp fun hlt => hex ⟨g, hg, hlt⟩)
    · exact h1 hIm

end Foliation.AllRanks.Local.Assembly
