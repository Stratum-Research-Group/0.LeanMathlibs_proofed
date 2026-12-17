import Foliation.AllRanks.Local.TerminalCase.TerminalChartInputs
import Foliation.AllRanks.Local.TerminalCase.ScaledListConstruction
import Foliation.CodimOne.CurvesInputs.LiftedResidueAlgebra

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Splitting Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement
open Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

noncomputable def cofactors (S : StrictHenselianSetting k Ω E) (dd : E) : Fin S.dim → E := by
  classical exact
  if h : ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.kummerNormalization) ∧ dd = ∑ i, S.regularParams i * c i then h.choose else 0

theorem cofactors_spec (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) (a : S.affineRing) (ha : a ∈ S.centrePrime) :
    (a : E) = ∑ i, S.regularParams i * cofactors S a i ∧ ∀ i, cofactors S a i ∈ S.kummerNormalization := by
  classical
  have h := exists_cofactors hS a ha
  unfold cofactors
  rw [dif_pos h]
  exact ⟨h.choose_spec.2, h.choose_spec.1⟩

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Splitting Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement
open Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem existsScaledList : ExistsScaledList (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hTS D hC hConv hMonD hPosD hDivD g hg fpc aij Bco eli elll hexp cst hcst hcstp C0
  have hSG := hTS.isStdG
  have hS := hSG.toIsStandardRings
  have hL1 := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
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
  let nd : Finset E := Finset.univ.image (fun p => (na p : E)) ∪ Finset.univ.image (fun p => (nb p : E)) ∪ {g}
  have hgnd : g ∈ nd := Finset.mem_union_right _ (Finset.mem_singleton_self g)
  have hnd : (∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b := by
    refine ⟨fun s hs => ?_, fun p => ⟨na p, ?_, nb p, ?_, hnab p⟩⟩
    · simp only [nd, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hs
      rcases hs with (⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl
      · exact ⟨na p, rfl, hna p⟩
      · exact ⟨nb p, rfl, hnb p⟩
      · exact hg.1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))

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

  let scaled : Finset E :=
    Div.biUnion (fun dd => Finset.univ.image (cofactors S dd)) ∪
      Finset.univ.image (fun x : Fin TS.ρ × S.CoordIndex × Fin S.dim => fpc x.1 x.2.1 x.2.2) ∪
      Finset.univ.image (fun x : Fin TS.ρ × Fin S.dim × Fin S.dim => aij x.1 x.2.1 x.2.2) ∪
      Finset.univ.image (fun x : Fin TS.ρ × Fin S.dim × Fin S.dim => eli x.1 x.2.1 x.2.2) ∪
      Finset.univ.image (fun x : Fin TS.ρ × Fin S.dim × Fin S.dim × Fin S.dim => elll x.1 x.2.1 x.2.2.1 x.2.2.2)
  have hdco : ∀ dd ∈ Div, dd = ∑ i, S.regularParams i * cofactors S dd i ∧ ∀ i, cofactors S dd i ∈ S.kummerNormalization ∧ cofactors S dd i ∈ scaled := by
    intro dd hdd
    obtain ⟨a, rfl, ha⟩ := hDiv dd hdd
    obtain ⟨h1, h2⟩ := cofactors_spec S hS a ha
    refine ⟨h1, fun i => ⟨h2 i, ?_⟩⟩
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))
    exact Finset.mem_biUnion.mpr ⟨_, hdd, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hscaled : ∀ h ∈ scaled, h ∈ S.strictHenselization := by
    intro h hh
    simp only [scaled, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with (((⟨dd, hdd, i, rfl⟩ | ⟨⟨j, p, i⟩, rfl⟩) | ⟨⟨j, i, i'⟩, rfl⟩) | ⟨⟨j, l, i⟩, rfl⟩) |
      ⟨⟨j, l, l', l''⟩, rfl⟩
    · exact hS.kummerNormalization_le ((hdco dd hdd).2 i).1
    · exact (hexp j).2.2.2.1 p i
    · exact (hexp j).2.2.2.2.1 i i'
    · exact (hexp j).2.2.2.2.2.1 l i
    · exact (hexp j).2.2.2.2.2.2.1 l l' l''

  let extra : Finset E := Finset.univ.image (fun x : Fin TS.ρ × Fin TS.ρ × Fin TS.ρ => cst x.1 x.2.1 x.2.2)
  have hextra : ∀ h ∈ extra, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation h := by
    intro h hh
    obtain ⟨⟨i, j, l⟩, -, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hO, -, hw⟩ := hcstp i j l
    refine ⟨?_, hw⟩
    have hδ : TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j ∈ divisibleValueGroup S.residueField :=
      (divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup l) (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup i))
        (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)
    have he : cst i j l = S.liftedMonomial (-(TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j)) *
        (S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * cst i j l) := by
      rw [← mul_assoc, mul_comm (S.liftedMonomial _), CodimOne.CurvesInputs.X_mul_X_neg_of_coefficientFieldLifts_of_isStdRg hS hL1 hδ, one_mul]
    rw [he]
    exact S.strictHenselization.mul_mem (up_mem_Osh_of_isStandardRings _) (hS.kummerNormalization_le hO)
  obtain ⟨C, M0, S0, Mx, hCC0, hOK, hext⟩ :=
    exists_scaledList_of_finsets S hSG Mon D.positiveValues Div genA nd sI (g0 : E) (cofactors S) scaled hMon hPosD hDiv hgenA' hnd hsI hg1 hdco
      hscaled extra hextra C0
  refine ⟨⟨Mon, D.positiveValues, Div, genA, nd, sI, (g0 : E), cofactors S, scaled, C, M0, S0, chosenLeadingCoeff S, Mx⟩, hOK, isLeadingCoeffOfIrreducible_chosenLeadingCoeff S,
    ?_, ?_, hCC0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ListsMatch
    refine ⟨?_, rfl, ?_⟩ <;> (ext x; simp [Mon, Div])
  · exact Or.inl (Or.inr hgnd)
  · intro j p i
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, p, i))))))
  · intro j i i'
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i, i')))))
  · intro j l i
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l, i))))
  · intro j l l' l''
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l, l', l'')))
  · intro i j l
    exact hext (cst i j l) (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l)))

end Foliation.AllRanks.Local.TerminalCase
