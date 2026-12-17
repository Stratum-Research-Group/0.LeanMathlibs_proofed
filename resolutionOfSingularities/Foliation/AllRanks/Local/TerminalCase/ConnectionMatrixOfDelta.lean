import Foliation.AllRanks.Local.TerminalCase.Statement.ChartData
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockAnyDerivationProofs

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement DenseDecomposition Foliation.AllRanks.Local.DenseDecomposition Local.Statement Splitting

section Comb

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem derivation_finset_sum_apply {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation k A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]

theorem lieDeriv_eq_sum_smul_of_derivation_finLinearCombination {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh)
    {ι : Type} [Fintype ι] (c : ι → algClosureInCompletion K) (Da : ι → Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (Dha : ι → Derivation k Ω Ω) (hexta : ∀ a, ExtendsDerivation (Da a) (Dha a))
    (hDh : Dh = ∑ a, (c a : Ω) • Dha a) (hD : ∀ h, D h = ∑ a, c a * Da a h)
    (hDD : ∀ a, Dha a ∈ boundedDerivations k Ω) (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) :
    lieDeriv hext ω = ∑ a, (c a : Ω) • lieDeriv (hexta a) ω := by
  have hb : ∀ θ : Derivation k (algClosureInCompletion K) Ω, derivationBracket hext θ =
      ∑ a, (c a : Ω) • derivationBracket (hexta a) θ - ∑ a, θ (c a) • derivationRestrictKa K (Dha a) := by
    intro θ
    ext h
    rw [derivationBracket_apply, hDh, hD h, Derivation.sub_apply, derivation_finset_sum_apply, derivation_finset_sum_apply,
      derivation_finset_sum_apply, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Derivation.smul_apply, derivationBracket_apply, derivationRestrictKa_apply, smul_eq_mul, Derivation.leibniz]
    have e1 : Dha a (h : Ω) = ((Da a h : algClosureInCompletion K) : Ω) := hexta a h
    rw [e1]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    ring
  ext θ
  rw [lieDeriv_apply, hb θ, map_sub, map_sum, map_sum, LinearMap.sum_apply]
  have h0 : ∀ a, ω (θ (c a) • derivationRestrictKa K (Dha a)) = 0 := by
    intro a
    rw [map_smul]
    have hmem : derivationRestrictKa K (Dha a) ∈ boundedDerivationsRestricted K := Submodule.mem_map_of_mem (hDD a)
    have := (Submodule.mem_dualAnnihilator ω).1 hω _ hmem
    rw [this, smul_zero]
  simp only [h0, Finset.sum_const_zero, sub_zero, hDh, map_smul, LinearMap.smul_apply, smul_eq_mul, lieDeriv_apply]
  rw [derivation_finset_sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  ring

end Comb

section Link

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

open Curves.LocalToGlobal

theorem coeff_eq_of_sum_smul_relativeDifferentialDense_eq {K : IntermediateField k Ω} {F : MonomialFrame K} (S : DenseBlockData F) (hS : IsStandardDenseData S)
    (hB : TowerFieldsBasicFacts K F) (v w : Fin S.trdeg → Ω)
    (h : ∑ q, v q • S.relativeDifferentialDense q = ∑ q, w q • S.relativeDifferentialDense q) : v = w := by
  have hdz := partialDenseExists_of_dfree S hS hB
  funext q
  have h1 := congrArg (fun f : Module.Dual Ω S.relativeDerivations => f ⟨S.partialDenseDerivation q, partialDenseDerivation_mem_Wz S hdz q⟩) h
  have hev : ∀ b, S.relativeDifferentialDense b ⟨S.partialDenseDerivation q, partialDenseDerivation_mem_Wz S hdz q⟩ = if b = q then 1 else 0 := by
    intro b
    show differentialOf K (S.denseBlock b) (S.partialDenseDerivation q) = _
    rw [show S.denseBlock b = ((blockVariableInKa S hS b : algClosureInCompletion K) : Ω) from rfl, evalAt_apply, partialDenseDerivation_blockVariableInKa S hS hdz]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hev, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact h1

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ]

theorem scaledFrameAnchor_mem_boundedDerivations' (TS : Statement.TerminalSettingData S Ξ) (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : TS.frame.scaledFrameAnchor S.frame j ∈ boundedDerivations k Ω :=
  show (∑ a, TS.frame.scaledFrameMatrix S.frame j a • TS.toCoordData.algebroid.basisAnchor a) ∈ boundedDerivations k Ω from Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hT.isTerminalData.isAlgebroid.basisAnchor_mem a)

theorem frame_coord_mem_Ka (TS : Statement.TerminalSettingData S Ξ) (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) (hfree : IsStandardDenseData (TS.denseBlockData j))
    (hB : TowerFieldsBasicFacts S.residueField S.frame) (a : Fin TS.ρ) : TS.frame.scaledFrameMatrix S.frame j a ∈ algClosureInCompletion S.residueField := by
  show S.frame.valuePow (TS.frame.frameExponent j) * TS.frame.frameMatrix j a ∈ algClosureInCompletion S.residueField
  refine mul_mem ?_ (K_le_Ka _ (hT.isTerminalFrame.frameMatrix_mem_field j a))
  exact towerTopField_le_Ka_of_dfree_basic (TS.denseBlockData j) hfree hB (frameFieldAlgClosure_le_towerTopField_of_dfree (TS.denseBlockData j) hfree hB
    (xpow_mem_frameFieldAlgClosure hfree.std.2 (hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)))

theorem scaledFrameAnchor_eq_and_B_eq_nablaMatrix (TS : Statement.TerminalSettingData S Ξ) (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ)
    (hDj : ∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a)
    (hbdd : ⊥ < derivationOrderOn (algClosureInCompletion S.residueField) (fun a => ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω))) :
    (TS.denseBlockData j).extendedDerivation = TS.frame.scaledFrameAnchor S.frame j ∧
    ∀ l q : Fin S.denseBlockLength, (TS.denseBlockData j).connectionEntry l q = TS.toCoordData.module₁.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l q := by
  classical
  have hfree : IsStandardDenseData (TS.denseBlockData j) := ⟨hT.denseBlock_derivationFree.std, hT.denseBlock_derivationFree.maxThick, hT.denseBlock_derivationFree.tower_mem, hT.denseBlock_derivationFree.z_mem,
    hT.denseBlock_derivationFree.z_indep, hT.denseBlock_derivationFree.z_span, hT.denseBlock_derivationFree.Rf_isChart⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hC10, -, -,
    -, -, hC15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std S.residueField S.frame hfree.std
  have hLJ := towerTopField_le_Ka_of_dfree_basic (TS.denseBlockData j) hfree hB
  have hdd := scaledFrameAnchor_mem_boundedDerivations' TS hT j
  have hspec := extendedDerivation_mem_boundedDerivations_and_eq_on_towerTopField (TS.denseBlockData j) hfree hC15 hLJ
  have hDh : (TS.denseBlockData j).extendedDerivation = TS.frame.scaledFrameAnchor S.frame j := by
    refine eq_of_mem_boundedDerivations_of_agree_towerTopField (TS.denseBlockData j) hfree hC15 hspec.1 hdd fun a => ?_
    rw [hspec.2 a]
    have e : (TS.denseBlockData j).derivationFn (a : Ω) = ((TS.residueFrameDeriv j ⟨a, hLJ a.2⟩ : algClosureInCompletion S.residueField) : Ω) :=
      derivationToFun_coe_Ka (TS.residueFrameDeriv j) ⟨a, hLJ a.2⟩
    rw [e, hDj]
  refine ⟨hDh, ?_⟩
  have hext : ExtendsDerivation (TS.denseBlockData j).derivation (TS.denseBlockData j).extendedDerivation := fun h => by
    rw [hDh]; exact (hDj h).symm
  have hdz := partialDenseExists_of_dfree (TS.denseBlockData j) hfree hB
  have hc := (derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz (TS.denseBlockData j) hfree hC15 hB).2

  have hres : ∀ l, (TS.denseBlockData j).restrictToRelative (normalDz (TS.denseBlockData j) l) = (TS.denseBlockData j).relativeDifferentialDense l := by
    intro l
    unfold normalDz
    rw [restrictToRelative_eq_dualMap, map_sub, map_sum]
    simp [map_smul, ← restrictToRelative_eq_dualMap, restrictToRelative_dualCoordForm_eq_zero (TS.denseBlockData j) hfree hB, DenseBlockData.relativeDifferentialDense]
  have hom : ∀ l, TS.dzPreimage l = normalDz (TS.denseBlockData j) l := by
    intro l
    show (TS.denseBlockData j).liftToNormal ((TS.denseBlockData j).relativeDifferentialDense l) = _
    rw [← hres l, liftToNormal_restrictToRelative (TS.denseBlockData j) hc _ (nn_mem_normalSubmodule (TS.denseBlockData j) hfree hC15 hB hC10 l)]
  have homNN : ∀ l, TS.dzPreimage l ∈ normalSubmodule S.residueField := fun l => by
    rw [hom l]; exact nn_mem_normalSubmodule (TS.denseBlockData j) hfree hC15 hB hC10 l
  have homR : ∀ l, (TS.denseBlockData j).restrictToRelative (TS.dzPreimage l) = (TS.denseBlockData j).relativeDifferentialDense l := fun l => by rw [hom l, hres l]
  choose Da hexta hLa using hT.connection₁_spec
  let c : Fin TS.ρ → algClosureInCompletion S.residueField := fun a => ⟨TS.frame.scaledFrameMatrix S.frame j a, frame_coord_mem_Ka TS hT j hfree hB a⟩
  have hDh' : (TS.denseBlockData j).extendedDerivation = ∑ a, (c a : Ω) • TS.anchor a := by rw [hDh]; rfl
  have hD : ∀ h, (TS.denseBlockData j).derivation h = ∑ a, c a * Da a h := by
    intro h
    apply Subtype.ext
    have e1 : ((TS.denseBlockData j).derivation h : Ω) = TS.frame.scaledFrameAnchor S.frame j (h : Ω) := hDj h
    rw [e1]
    show (∑ a, TS.frame.scaledFrameMatrix S.frame j a • TS.anchor a) (h : Ω) = _
    rw [derivation_finset_sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    change (c a : Ω) * TS.anchor a (h : Ω) = _
    congr 1
    exact hexta a h
  intro l q
  have h10 := Foliation.AllRanks.Local.DenseDecomposition.normalConnectionMatrixFormulaForAllData S.residueField S.frame (TS.denseBlockData j) hfree hbdd hext l
  have hcomb := lieDeriv_eq_sum_smul_of_derivation_finLinearCombination hext c Da TS.anchor hexta hDh' hD (fun a => hT.isTerminalData.isAlgebroid.basisAnchor_mem a) (TS.dzPreimage l) (homNN l)
  have hnab : (TS.denseBlockData j).normalConnection hext ((TS.denseBlockData j).relativeDifferentialDense l) =
      ∑ b, (∑ a, TS.frame.scaledFrameMatrix S.frame j a * TS.connMatrix₁ a l b) • (TS.denseBlockData j).relativeDifferentialDense b := by
    show (TS.denseBlockData j).restrictToRelative (lieDeriv hext (TS.dzPreimage l)) = _
    have homR' : ∀ b : Fin S.denseBlockLength, (TS.denseBlockData j).relativeDerivations.subtype.dualMap (TS.dzPreimage b) = (TS.denseBlockData j).relativeDifferentialDense b := homR
    simp only [hcomb, restrictToRelative_eq_dualMap, map_sum, map_smul, hLa, homR', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_smul]
  rw [h10] at hnab
  have := coeff_eq_of_sum_smul_relativeDifferentialDense_eq (TS.denseBlockData j) hfree hB _ _ hnab
  have hq := congrFun this q
  rw [hq]
  show _ = (∑ a, TS.frame.scaledFrameMatrix S.frame j a • TS.connMatrix₁ a) l q
  simp [Matrix.sum_apply, Matrix.smul_apply]

end Link

end Foliation.AllRanks.Local.TerminalCase
