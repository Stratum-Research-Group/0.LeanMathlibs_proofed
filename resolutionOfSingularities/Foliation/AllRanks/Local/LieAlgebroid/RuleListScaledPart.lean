import Foliation.AllRanks.Local.TerminalCase.ScaledListExists

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Statement Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem exists_ruleList_containing (S : StrictHenselianSetting k Ω E) (hSG : IsGradedStandard S) (D : RationalCharts.UniformizationData k Ω E) (hC : SameTowerData S D)
    (hConv : D.StandingConventions) (hMonD : ∀ a ∈ D.monomials, a ∉ D.supportPrime) (hPosD : ∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ)
    (hDivD : ∀ a ∈ D.divisorEquations, a ∈ D.supportPrime) (sc : Finset E) (hsc : ∀ h ∈ sc, h ∈ S.strictHenselization) :
    ∃ L : TowerChartList S, L.IsValid ∧ IsLeadingCoeffOfIrreducible S L.towerDenominator ∧ ListsMatch S D L ∧ ∀ h ∈ sc, h ∈ L.scaledList := by
  classical
  have hS := hSG.toIsStandardRings
  have hAmem : ∀ a : D.A, (a : E) ∈ S.affineRing := fun a => by rw [← hC.A_eq]; exact a.2
  let Mon : Finset E := D.monomials.image (fun a : D.A => (a : E))
  let Div : Finset E := D.divisorEquations.image (fun a : D.A => (a : E))
  have hMon : ∀ s ∈ Mon, MemRingOutsidePrime S s := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨⟨a, hAmem a⟩, rfl, fun hp => hMonD a ha ?_⟩
    obtain ⟨b, hb, hbp⟩ := (hC.pT_iff a).mpr ⟨⟨a, hAmem a⟩, rfl, hp⟩
    have hba : b = a := Subtype.ext hb
    exact hba ▸ hbp
  have hDiv : ∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime := by
    intro dd hdd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hdd
    exact (hC.pT_iff a).mp ⟨a, rfl, hDivD a ha⟩
  obtain ⟨genA, hgenA⟩ := hS.affineRing_fg
  have hgenA' : (genA : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (genA : Set E) = S.affineRing :=
    ⟨fun x hx => hgenA ▸ Algebra.subset_adjoin hx, hgenA⟩
  choose na nb hna hnb hnab using hS.residueCoordLift_fraction
  let nd : Finset E := Finset.univ.image (fun p => (na p : E)) ∪ Finset.univ.image (fun p => (nb p : E))
  have hnd : (∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b := by
    refine ⟨fun s hs => ?_, fun p => ⟨na p, ?_, nb p, ?_, hnab p⟩⟩
    · simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨na p, rfl, hna p⟩
      · exact ⟨nb p, rfl, hnb p⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  choose sI hsI using exists_memRingOutsidePrime_mul_param_isIntegral hS
  obtain ⟨g0, hg0, hnorm, hwP⟩ := hConv.2
  have hg0M : (g0 : E) ∈ Mon := Finset.mem_image_of_mem _ hg0
  have hg1 : (g0 : E) ∈ Mon ∧ MemRingOutsidePrime S (g0 : E) ∧ 0 < realValuation S (g0 : E) ∧ realValuation S (g0 : E) ∈ D.positiveValues := by
    have hI := hMon _ hg0M
    have hev : S.residueEval (g0 : E) = D.ρ g0 := (hC.ρ_eq g0).symm
    have h0 : S.residueEval (g0 : E) ≠ 0 := ev_ne_zero_of_memRingOutsidePrime hS hI
    refine ⟨hg0M, hI, ?_, ?_⟩
    · show 0 < -Real.log ‖S.residueEval (g0 : E)‖
      rw [hev] at h0 ⊢
      exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr h0) hnorm)
    · show addValReal (S.residueEval (g0 : E)) ∈ D.positiveValues
      rw [hev]; exact hwP
  let scaled : Finset E := Div.biUnion (fun dd => Finset.univ.image (cofactors S dd)) ∪ sc
  have hdco : ∀ dd ∈ Div, dd = ∑ i, S.regularParams i * cofactors S dd i ∧ ∀ i, cofactors S dd i ∈ S.kummerNormalization ∧ cofactors S dd i ∈ scaled := by
    intro dd hdd
    obtain ⟨a, rfl, ha⟩ := hDiv dd hdd
    obtain ⟨h1, h2⟩ := cofactors_spec S hS a ha
    refine ⟨h1, fun i => ⟨h2 i, ?_⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hdd, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hscaled : ∀ h ∈ scaled, h ∈ S.strictHenselization := by
    intro h hh
    rcases Finset.mem_union.1 hh with hh | hh
    · obtain ⟨dd, hdd, hh⟩ := Finset.mem_biUnion.1 hh
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hh
      exact hS.kummerNormalization_le ((hdco dd hdd).2 i).1
    · exact hsc h hh
  obtain ⟨C, M0, S0, Mx, -, hOK, -⟩ :=
    exists_scaledList_of_finsets S hSG Mon D.positiveValues Div genA nd sI (g0 : E) (cofactors S) scaled hMon hPosD hDiv hgenA' hnd hsI hg1 hdco
      hscaled ∅ (fun h hh => absurd hh (Finset.notMem_empty h)) 0
  refine ⟨⟨Mon, D.positiveValues, Div, genA, nd, sI, (g0 : E), cofactors S, scaled, C, M0, S0, chosenLeadingCoeff S, Mx⟩, hOK, isLeadingCoeffOfIrreducible_chosenLeadingCoeff S,
    ?_, fun h hh => Finset.mem_union_right _ hh⟩
  unfold ListsMatch
  refine ⟨?_, rfl, ?_⟩ <;> (ext x; simp [Mon, Div])

end Foliation.AllRanks.Local.LieAlgebroid
