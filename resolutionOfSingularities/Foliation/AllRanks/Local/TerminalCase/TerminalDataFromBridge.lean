import Foliation.AllRanks.Local.TerminalCase.Statement.FromBridge
import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.TerminalCase.TerminalDataFromBridgeInputs
import Foliation.AllRanks.Local.TerminalCase.LieDerivativeMatrixInCompletion
import Foliation.AllRanks.Local.TerminalCase.AnchorPreservesResidueField
import Foliation.AllRanks.Local.TerminalCase.GaugeChangeOfModuleBasis
import Foliation.AllRanks.Local.TerminalCase.GaloisStableLatticeBasis

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule DenseTowers SplittingOperator Local.Statement TerminalCase Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem relativeDifferentialDense_apply_dual_basis (S : DenseBlockData F) (hS : Statement.IsStandardDenseData S) (hdz : S.PartialDenseExists)
    (b : Module.Basis (Fin S.trdeg) Ω S.relativeDerivations) (hb : ∀ q, ((b q : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = S.partialDenseDerivation q)
    (l q : Fin S.trdeg) : S.relativeDifferentialDense l (b q) = if l = q then 1 else 0 := by
  classical
  have hzK : S.denseBlock l ∈ algClosureInCompletion K := mem_relAlgClosure_of_mem K (hS.z_mem l)
  show differentialOf K (S.denseBlock l) ((b q : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = _
  rw [hb q]
  unfold differentialOf
  rw [dif_pos hzK, dform_apply, partialDenseDerivation_apply]
  have := (dz_spec S hdz q).2 l
  rw [derivationToFun_coe_Ka (S.partialDense q) ⟨S.denseBlock l, hzK⟩] at this
  exact this

theorem hat_pi_single (A : AlgebroidData k Ω) (j : Fin A.ρ) : A.anchor (Pi.single j 1) = A.basisAnchor j := by
  classical
  simp [AlgebroidData.anchor, Pi.single_apply]

theorem connMatrixAt_pi_single {A : AlgebroidData k Ω} (M : AlgebroidModule A) (j : Fin A.ρ) : M.connMatrixAt (Pi.single j 1) = M.connMatrix j := by
  classical
  simp [AlgebroidModule.connMatrixAt, Pi.single_apply]

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule DenseTowers SplittingOperator Local.Statement TerminalCase Splitting LieAlgebroid Statement Statement.RationalCharts Matrix

theorem terminalData_of_bridge_of_inputs (h2 : ResidueLieAlgebroidStructure.{u}) (h3 : PhiUltrametricAndBracketCompatible.{u}) (h4 : ResidueConnectionsFlat.{u}) (h5 : ResidueDataSymmetries.{u})
    (h11 : IsotropyActsWithoutNilpotents.{u}) (hdf : DerivationFreeDataExist.{u}) (hch : StructureConstantsHomogeneous.{u}) : GaloisFixedBasisOfBridge.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont bd hbd T₁ T₂ htl1 htl2 hterm
  classical
  have hstd : IsStandardFramedSetup D.residueField ch.frameOfResidueField := hok.isStandardFrame
  obtain ⟨T, c2', z, Rf, hdf'⟩ := hdf k Ω D.residueField ch.frameOfResidueField hstd
  have hrank := (CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree _ hdf').2.2.2.2.1
  have hom := hok.isFirstNormalBasis
  have hrank' : Module.finrank Ω (normalSubmodule D.residueField) = ch.firstNormalRank := by
    let v : Fin ch.firstNormalRank → normalSubmodule D.residueField := fun a => ⟨ch.firstNormalBasis a, hom.1 a⟩
    have hli : LinearIndependent Ω v := LinearIndependent.of_comp (normalSubmodule D.residueField).subtype hom.2.1
    have hsp : ⊤ ≤ Submodule.span Ω (Set.range v) := by
      rintro ⟨ω, hω⟩ -
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hom.2.2 ω hω)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, Subtype.ext ?_⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact hc
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
  have hc2 : c2' = ch.firstNormalRank := hrank.symm.trans hrank'
  subst hc2
  set S0 : DenseBlockData ch.frameOfResidueField := ⟨0, T, ch.firstNormalRank, z, Rf⟩ with hS0
  obtain ⟨⟨-, -⟩, hdz, ⟨b, hb⟩, -, -, hbij⟩ := CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree S0 hdf'
  have he : ∀ l, S0.liftToNormal (S0.relativeDifferentialDense l) ∈ normalSubmodule D.residueField ∧ S0.restrictToRelative (S0.liftToNormal (S0.relativeDifferentialDense l)) = S0.relativeDifferentialDense l :=
    fun l => liftToNormal_mem_and_restrict_eq S0 hbij (S0.relativeDifferentialDense l)
  have hPex : ∀ l : Fin ch.firstNormalRank, ∃ c : Fin ch.firstNormalRank → Ω, ∑ m, c m • ch.firstNormalBasis m = S0.liftToNormal (S0.relativeDifferentialDense l) := fun l =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hom.2.2 _ (he l).1)
  choose P0 hP using hPex
  set P : Matrix (Fin ch.firstNormalRank) (Fin ch.firstNormalRank) Ω := P0 with hPdef
  have hPu : IsUnit P.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hvP⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    apply hv0
    have hsum : ∑ l, v l • S0.liftToNormal (S0.relativeDifferentialDense l) = 0 := by
      calc ∑ l, v l • S0.liftToNormal (S0.relativeDifferentialDense l) = ∑ l, v l • ∑ m, P l m • ch.firstNormalBasis m :=
            Finset.sum_congr rfl fun l _ => by rw [hP l]
        _ = ∑ m, (v ᵥ* P) m • ch.firstNormalBasis m := by
            simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
            rw [Finset.sum_comm]
        _ = 0 := by rw [hvP]; simp
    have hsum' : ∑ l, v l • S0.relativeDifferentialDense l = 0 := by
      have := congrArg S0.restrictToRelative hsum
      rw [restrictToRelative_sum_smul] at this
      simp only [fun l => (he l).2] at this
      rw [this]
      ext θ; simp [DenseBlockData.restrictToRelative]
    funext q
    have := congrArg (fun f => f (b q)) hsum'
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      relativeDifferentialDense_apply_dual_basis S0 hdf' hdz b hb, smul_eq_mul, mul_ite, _root_.mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, LinearMap.zero_apply] at this
    rw [Pi.zero_apply]
    exact this

  have hv : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  obtain ⟨hfin, hsym⟩ := h5 k Ω E n ρ D ch hok hcont
  obtain ⟨hsymG, hsymC⟩ := hsym bd hbd
  obtain ⟨-, -, -, hrest, -⟩ := h2 k Ω E n ρ D ch hok hcont
  obtain ⟨hcstK, habK, hancDD, hself, hanti, hbrk, hjac, -, hdeg⟩ :=
    hrest bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
  have habbrk := h3.2 k Ω E n ρ D ch hok hcont bd.anchor bd.structureConstants bd.boundaryCoefficients hbd.isResidueDerivation hbd.isStructureConstants hbd.isBoundaryCoefficients
  obtain ⟨-, -, hL4⟩ := h4 k Ω E n ρ D ch hok hcont bd.anchor hbd.isResidueDerivation
  obtain ⟨hB2K, hB2deg, hfl1, hfl2, hnab0⟩ := hL4 bd hbd
  have hA : bd.toAlgebroid.IsLieRinehart := ⟨hancDD, hself, hanti, hbrk, habbrk, hjac⟩
  refine ⟨P, decompositionChangeOfBasis T₁ P, hPu, ⟨T, z, Rf, hdf', fun l => hP l⟩, fun g => rfl, ?_⟩
  refine
    { isAlgebroid := hA
      flat₁ := moduleChangeOfBasis_flat hbrk bd.firstNormalModule hfl1 P hPu
      flat₂ := hfl2
      noNilpotent := h11 k Ω E n ρ D ch hok hcont bd hbd
      decomp₁_isTurrittin := decompositionChangeOfBasis_isTurrittin T₁ P hPu htl1
      decomp₂_isTurrittin := htl2
      structConst_mem_khat := fun a b m => subset_closure (hcstK a b m)
      boundaryCoeff_mem_khat := fun a i => subset_closure (habK a i)
      connMatrix₁_mem_khat := ?_
      connMatrix₂_mem_khat := fun j l l' => subset_closure (hB2K j l l')
      anchor_commutes_galois := ?_
      anchor_eq_zero_of_degree_ne_zero := hdeg
      structConst_homogeneous := ?_
      connMatrix₁_eq_zero_of_degree_ne_zero := ?_
      connMatrix₂_homogeneous := fun j l l' hne => by
        by_contra hc
        exact hne (hB2deg j l l' hc)
      tauSeminorm_le_anchorOrder := fun X hX => hterm X hX }
  · intro j l l'
    obtain ⟨Dj, hext, hB⟩ := hbd.isFirstConnection j
    exact lieDerivative_matrix_mem_completionIn hstd T ch.firstNormalRank z Rf hdf' ch.firstNormalBasis hom.1 hom.2.1 P hPu hP (bd.anchor j) (hancDD j)
      (anchor_maps_KT hv (hok.isHomogeneousBasis.inTTxi j) (hbd.isResidueDerivation j)) Dj hext (bd.firstConnectionMatrix j) hB l l'
  · intro j σ hσ h h' hh
    obtain ⟨S, hS, hU, -, hsc⟩ := hsymG σ hσ
    have hh' : h' = S.fieldAut h := continuousExtensionMapsTo_right_unique_of_mem_gdec hσ hh (hsc h)
    have hcomm : bd.anchor j (S.fieldAut h) = S.fieldAut (bd.anchor j h) := by
      have h1 := hS.anchor_act (Pi.single j 1) h
      have hs : S.actAlgebroid (Pi.single j 1) = Pi.single j 1 := by
        unfold AlgebroidSymmetry.actAlgebroid
        rw [hU, Matrix.vecMul_one]
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_apply, hij]
      rw [hs, hat_pi_single] at h1
      exact h1
    rw [hh', hcomm]
    exact hsc _
  · refine hch k Ω D.residueField ch.frameOfResidueField bd.toAlgebroid bd.firstNormalModule bd.secondNormalModule (KummerGradingGroup D) ch.basisDegreeClass hok.isValid.1.algClosedΩ hfin ?_
    intro chr
    obtain ⟨S, hS, hsc, hU, -, -⟩ := hsymC chr
    exact ⟨S, hS, hsc, hU⟩
  · intro j hj
    obtain ⟨hanc0, -⟩ := hdeg j hj
    have hB0 : bd.firstConnectionMatrix j = 0 := by
      have h1 := hnab0 (Pi.single j 1) (by rw [hat_pi_single]; exact hanc0)
      rwa [connMatrixAt_pi_single] at h1
    show Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P = 0
    rw [hanc0, hB0]
    have h00 : entrywiseDeriv (0 : Derivation k Ω Ω) P = 0 := by ext i i'; simp [entrywiseDeriv]
    rw [Statement.gaugeTransform, h00]
    simp

end Foliation.AllRanks.Local.TerminalCase
