import Foliation.AllRanks.Local.TerminalCase.BridgeToTerminalData
import Foliation.AllRanks.Local.TerminalCase.LiftToNormalLinearity
import Foliation.AllRanks.Local.TerminalCase.NewBoundaryCompletion
import Foliation.AllRanks.Local.TerminalCase.TowerRescaling
import Foliation.AllRanks.Local.DenseDecomposition.ChangeOfDenseCoordinates
import Foliation.Curves.Local.BoundedCase.InputStatementProofs

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.NormalModule Foliation.AllRanks.Local.DenseDecomposition Foliation.AllRanks.Local.DenseDecomposition Foliation.AllRanks.Local.Statement Foliation.AllRanks.Local.Splitting Foliation.AllRanks.Local.LieAlgebroid Foliation.AllRanks.Local.TerminalCase.Statement Foliation.AllRanks.Local.TerminalCase Foliation.Statement.RationalCharts Matrix Foliation.AllRanks.Local.TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem existsBlockAndParameterChange_holds : ExistsBlockAndParameterChange (k := k) (Ω := Ω) (E := E) := by
  classical
  intro n ρ D ch hchar hOK _hImC bd _hbd TL1 TL2 _hT1 _hT2 _hterm P T₁' hBr fr hfr Ty g hTy hg R0 hR0 hgam L hL
  haveI := hchar
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hstd : IsStandardFramedSetup D.residueField ch.frameOfResidueField := hOK.isStandardFrame
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hOK.isValid.1.toIsValidWithoutGoodOrDensity
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hB, -, -, -, -⟩ := allStatements_of_std D.residueField ch.frameOfResidueField hstd
  obtain ⟨hPu, ⟨Tb, zb, Rfb, hSb, hPom⟩, -, -⟩ := hBr

  have hg1 : ∀ p, g p ∈ divisibleValueGroup D.residueField := fun p => by
    have hle : AddSubmonoid.closure (Set.range fr.frameExponent) ≤ (divisibleValueGroup D.residueField).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨j, rfl⟩; exact hfr.frameExponent_mem_divisibleValueGroup j)
    exact hle (hg p).1
  have hg2 : ∀ p, g p ∈ R0.lattice := fun p => by
    have hle : AddSubmonoid.closure (Set.range fr.frameExponent) ≤ R0.lattice.toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (by rintro _ ⟨j, rfl⟩; exact hgam j)
    exact hle (hg p).1
  have hTkmax : (rescaledTower ch.frameOfResidueField Ty g).IsMaximalThick ch.frameOfResidueField := (rescaledTower_isMaxThick hstd Ty g hg1).1 hTy
  have hTkK : ∀ p, (rescaledTower ch.frameOfResidueField Ty g).elemAt p ∈ D.residueField := fun p => (hg p).2
  have hRk : (rescaledChart R0 g).IsTowerChart := (rescaledChart_isChart hstd Ty R0 g hg1 hg2).2 hR0

  obtain ⟨c2', z0, hz0K, -, hz0i, hz0s⟩ := Foliation.Curves.Local.BoundedCase.integralTranscendenceBasisExists D.residueField ch.frameOfResidueField hstd (rescaledTower ch.frameOfResidueField Ty g) hTkmax hTkK
  have hS0' : Foliation.Statement.IsStandardDenseData (⟨0, rescaledTower ch.frameOfResidueField Ty g, c2', z0, rescaledChart R0 g⟩ : DenseBlockData ch.frameOfResidueField) :=
    ⟨hstd, hTkmax, hTkK, hz0K, hz0i, hz0s, hRk⟩
  have hc : c2' = ch.firstNormalRank := by
    obtain ⟨-, -, -, -, h1, -⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree _ hS0'
    obtain ⟨-, -, -, -, h2, -⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree _ hSb
    exact h1.symm.trans h2
  subst hc
  set S0 : DenseBlockData ch.frameOfResidueField := terminalBlockData ch.frameOfResidueField Ty g R0 z0 with hS0def
  have hS0 : Foliation.Statement.IsStandardDenseData S0 := hS0'
  set Sb : DenseBlockData ch.frameOfResidueField := ⟨0, Tb, ch.firstNormalRank, zb, Rfb⟩ with hSbdef
  obtain ⟨-, hdz0, -, -, -, hbij0⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree S0 hS0
  obtain ⟨-, hdzb, -, -, -, hbijb⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree Sb hSb
  set e : Fin ch.firstNormalRank → DerivationDual k (algClosureInCompletion D.residueField) Ω := fun l => ∑ m, P l m • ch.firstNormalBasis m with hedef
  have he_lift : ∀ l, e l = Sb.liftToNormal (Sb.relativeDifferentialDense l) := hPom
  have he_ind : LinearIndependent Ω e := Foliation.AllRanks.Local.TerminalCase.linearIndependent_sum_smul_of_isUnit_det P hPu ch.firstNormalBasis hOK.isFirstNormalBasis.2.1
  have heN : ∀ l, e l ∈ normalSubmodule D.residueField := fun l => by rw [he_lift]; exact (liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq Sb hbijb _).1

  set C : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω := fun l q => e l (S0.partialDenseDerivation q) with hCdef
  have hCe : ∀ l, e l = ∑ q, C l q • S0.liftToNormal (S0.relativeDifferentialDense q) := fun l =>
    eq_sum_liftToNormal_relativeDifferentialDense_of_mem_normalSubmodule S0 hS0 hB hdz0 hbij0 (e l) (heN l)
  have hCK : ∀ l q, C l q ∈ completionIn D.residueField := fun l q => by
    show e l (S0.partialDenseDerivation q) ∈ completionIn D.residueField
    rw [he_lift]; exact liftToNormal_coord_mem_completionIn hstd S0 Sb hS0 hSb l q
  have hCu : IsUnit C.det := Foliation.AllRanks.Local.TerminalCase.isUnit_det_of_linearIndependent_eq_sum_smul e _ he_ind C hCe
  set T1 : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω := Matrix.of fun i j => L.adaptedBasis₁ i j with hT1def
  have hT1u : IsUnit T1.det := by
    have h := hL.latticeBasis₁_sameRowLattice_adapted.1
    rw [Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hT2u : IsUnit L.adaptedBasis₂.det := by
    have h := hL.latticeBasis₂_sameRowLattice_adapted.1
    rw [Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  set M : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω := T1 * C with hMdef
  have hMK : ∀ i l, M i l ∈ completionIn D.residueField := fun i l => by
    rw [hMdef, Matrix.mul_apply]
    exact Foliation.Curves.Local.ThickTowers.sum_mem_khat _ fun j _ => Foliation.Curves.Local.ThickTowers.mul_mem_khat (Kh_subset_completionIn D.residueField hstd.1 (hL.adaptedBasis₁_mem_kh i j)) (hCK j l)
  have hMu : IsUnit M.det := by rw [hMdef, Matrix.det_mul]; exact hT1u.mul hCu

  obtain ⟨znew, hS1, -, -, ε, hε, hdzW⟩ := changeOfDenseCoordinatesExists D.residueField ch.frameOfResidueField S0 hS0 M hMK hMu L.exponentBound
  set S1 : DenseBlockData ch.frameOfResidueField := S0.withDenseBlock znew with hS1def
  obtain ⟨-, -, -, -, -, hbij1⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree S1 hS1
  set ε' : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω := Matrix.of fun i j => ε i j with hε'
  have hdzW' : ∀ i, S1.relativeDifferentialDense i = ∑ q, (1 + ε') i q • ∑ l, M q l • S0.relativeDifferentialDense l := fun i => hdzW i
  have hlift1 : ∀ i : Fin ch.firstNormalRank, S1.liftToNormal (S1.relativeDifferentialDense i) = ∑ q, ((1 + ε') * M) i q • S0.liftToNormal (S0.relativeDifferentialDense q) := by
    intro i
    have h1 : S1.relativeDifferentialDense i = ∑ q, ((1 + ε') * M) i q • S0.relativeDifferentialDense q := by
      rw [hdzW' i]
      exact (Foliation.AllRanks.Local.TerminalCase.sum_smul_sum_smul_eq_sum_vecMul_smul (n := ch.firstNormalRank) M (fun l => S0.relativeDifferentialDense l) (fun q => (1 + ε') i q)).trans rfl
    rw [h1]
    exact Foliation.AllRanks.Local.TerminalCase.liftToNormal_sum_smul S1 hbij1 _ (fun q => S0.relativeDifferentialDense q)
  set Q₁ : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω := (1 + ε') * T1 with hQ₁def
  have hQC : Q₁ * C = (1 + ε') * M := by rw [hQ₁def, hMdef, Matrix.mul_assoc]
  have hliftQ : ∀ i : Fin ch.firstNormalRank, S1.liftToNormal (S1.relativeDifferentialDense i) = ∑ l, Q₁ i l • e l := by
    intro i
    rw [hlift1 i]
    have h2 : ∑ l, Q₁ i l • e l = ∑ l, Q₁ i l • ∑ q, C l q • S0.liftToNormal (S0.relativeDifferentialDense q) :=
      Finset.sum_congr rfl fun l _ => by rw [← hCe l]
    rw [h2, Foliation.AllRanks.Local.TerminalCase.sum_smul_sum_smul_eq_sum_vecMul_smul (n := ch.firstNormalRank) C (fun q => S0.liftToNormal (S0.relativeDifferentialDense q)) (fun l => Q₁ i l)]
    refine Finset.sum_congr rfl fun q _ => ?_
    show ((1 + ε') * M) i q • _ = (Q₁ * C) i q • _
    rw [hQC]
  have hQK : ∀ i l : Fin ch.firstNormalRank, Q₁ i l ∈ completionIn D.residueField := by
    intro i l
    have hN1 : S1.liftToNormal (S1.relativeDifferentialDense i) ∈ normalSubmodule D.residueField := (liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq S1 hbij1 _).1
    have hr := eq_sum_liftToNormal_relativeDifferentialDense_of_mem_normalSubmodule Sb hSb hB hdzb hbijb _ hN1
    have h3 : ∑ l, Q₁ i l • e l = ∑ l, S1.liftToNormal (S1.relativeDifferentialDense i) (Sb.partialDenseDerivation l) • e l := by
      rw [← hliftQ i]
      conv_lhs => rw [hr]
      exact Finset.sum_congr rfl fun l _ => by rw [he_lift]
    have := Foliation.AllRanks.Local.TerminalCase.eq_of_linearIndependent_sum_smul_eq e he_ind h3
    rw [congrFun this l]
    exact liftToNormal_coord_mem_completionIn hstd Sb S1 hSb hS1 i l

  obtain ⟨Q₂, ep₂, nnew, bnew, hQ2K, hQ2deg, hep2, hQ2eq, hcompl, hbdeg, hcls⟩ :=
    exists_newBoundaryCompletion hV hstd hOK.isParameterCompletion L.adaptedBasis₂ hL.adaptedBasis₂_mem_kh hT2u L.adaptedDegree₂ hL.adaptedBasis₂_homogeneous L.exponentBound
  refine ⟨znew, if ch.firstNormalRank = 0 then rescaledTower ch.frameOfResidueField Ty g else (rescaledTower ch.frameOfResidueField Ty g).snoc znew, nnew, bnew, ⟨Q₁, Q₂⟩,
    ⟨Foliation.AllRanks.Local.TerminalCase.isMaxThickTowerWithDenseBlock_of_isStandardDenseData hstd S1 hS1, hS1, hliftQ, hQK, ⟨⟨ε, hε, rfl⟩, hQ2K, hQ2deg, ⟨ep₂, hep2, hQ2eq⟩⟩, hcompl, hbdeg,
      hcls⟩⟩

end Foliation.AllRanks.Local.TerminalCase
