import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.BaseVariableProjection
import Desingularization.LogResolution.AdditivePolynomials.SeparatingPBasis
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {p n : ℕ}

lemma isContractingPolydisc_bot_of_isVirtualCoordinates {L : Type u} [Field L] [Algebra k L] {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}
    (h : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : FiberSystems.IsContractingPolydisc (⊥ : IntermediateField k L) η Φ :=
  ⟨h.const, h.contr, fun b hb => by
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]⟩

lemma map_algHom_id (f : MvPowerSeries (Fin n) P) : map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := by
  ext I; simp

lemma hasIntegralCoeffs_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (h : ∀ a b, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (M a b)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs M.det := by
  let M' : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries n P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have : M.det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries n P).subtype M'.det := by rw [RingHom.map_det]; rfl
  rw [this]; exact (M'.det).2

lemma det_linearPart_ne_zero_of_hasConstantNorm {j : ℕ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0 := by
  have h1 := h.1
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian at h1
  rw [RingHom.map_det] at h1
  convert h1 using 2
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_isPolydiscAutomorphism_of_model_eq (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFH : FiberSystems.FiberSystemHomogeneous k) (η : K →ₐ[k] P) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (ht : IsSeparatingBasis k t)
    (S S' : TangentModelData p η t j) (hM : S'.M = S.M) :
    ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
    (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S.Φ h) := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hp1 : 1 < p := hp.out.one_lt
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, hx, hxt⟩ := Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis.exists_isPBasis_intermediateField_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hsmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) :=
    ⟨(Cardinal.mk_le_mk_of_subset (by rintro _ ⟨y, rfl⟩; exact ⟨(y : K), rfl⟩)).trans_lt hsm.1, hsm.2⟩
  have hfib : FiberSystems.IsFiberSystem ⊥ x (η.comp S.M.val) S.Φ := (hVC S.M P n _ S.Φ S.vc hsmM).1 x hx
  have hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => S.Φ (x a)) :=
    (hFH S.M P n ⊥ x (η.comp S.M.val) S.Φ hP (relSeparable_bot_of_isSepBasis hx) hfib hsmM).1
  have hdet := det_linearPart_ne_zero_of_hasConstantNorm (hasConstantNorm_jacobian_baseCoordinate S hj x hxt hCN)
  obtain ⟨M', a', pm', bm', Φ', vc', base'⟩ := S'
  dsimp only at hM ⊢
  subst hM
  set S₂ : TangentModelData p η t j := ⟨S.M, a', pm', bm', Φ', vc', base'⟩ with hS₂
  have hfib' : FiberSystems.IsFiberSystem ⊥ x (η.comp S.M.val) Φ' := (hVC S.M P n _ Φ' vc' hsmM).1 x hx
  obtain ⟨τ, hτI, hτ⟩ := hfib.univ P (AlgHom.id k P) (fun _ => rfl) (Fin n) Φ'
    (by rw [AlgHom.id_comp]; exact isContractingPolydisc_bot_of_isVirtualCoordinates vc')
  obtain ⟨τ', hτ'I, hτ'⟩ := hfib'.univ P (AlgHom.id k P) (fun _ => rfl) (Fin n) S.Φ
    (by rw [AlgHom.id_comp]; exact isContractingPolydisc_bot_of_isVirtualCoordinates S.vc)
  simp only [map_algHom_id] at hτ hτ'
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero fun m => (hτI m).2
  have hs' : HasSubst τ' := hasSubst_of_constantCoeff_zero fun m => (hτ'I m).2
  have hfix1 : ∀ m, subst τ' (τ m) = X m := eq_X_of_subst_eq_of_isVirtualCoordinates S.vc hp1 _
    (fun m => constantCoeff_subst_eq_zero hs' (fun l => (hτ'I l).2) (hτI m).2)
    (fun h => by rw [← subst_comp_subst_apply hs hs', ← hτ, ← hτ'])
  have hfix2 : ∀ m, subst τ (τ' m) = X m := eq_X_of_subst_eq_of_isVirtualCoordinates vc' hp1 _
    (fun m => constantCoeff_subst_eq_zero hs (fun l => (hτI l).2) (hτ'I m).2)
    (fun h => by rw [← subst_comp_subst_apply hs' hs, ← hτ', ← hτ])
  have hAut : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ := isPolydiscAutomorphism_of_subst_eq_X (fun m => hτ'I m) (fun m => hτI m) hfix2
  have hbase : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (baseMap S hj i)) = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (baseMap S₂ hj i) := fun i => by
    have e1 := coordinateSeries_base_eq_baseToAll S hj i
    have e2 := coordinateSeries_base_eq_baseToAll S₂ hj i
    unfold baseToAll at e1 e2
    rw [← e1, ← hτ]
    exact e2
  set τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun i => subst (baseVars (P := P) hj) (τ (Fin.castLE hj i)) with hτu
  have hτup : ∀ i, τ (Fin.castLE hj i) = baseToAll hj (τu i) := fun i =>
    eq_subst_baseVars_of_subst_eq hj (baseMap S hj) (baseMap S₂ hj) hdet τ (fun m => (hτI m).2) hbase i
  have hτuI : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τu i) := fun i d => by
    rw [← coeff_mapDomain_castLE_baseToAll hj, ← hτup]; exact (hτI _).1 _
  have hτu0 : ∀ i, constantCoeff (τu i) = 0 := fun i => by
    rw [← constantCoeff_baseToAll hj, ← hτup]; exact (hτI _).2
  refine ⟨τ, τu, hAut, ⟨fun i => ⟨hτuI i, by rw [hτu0 i, norm_zero]; exact zero_lt_one⟩, ?_⟩,
    fun m => (hτI m).2, hτup, fun h h' hh => ?_⟩
  · have hjb := jacobian_eq_blockDet_mul_baseToAll hj τ τu hτup
    have hc := congrArg constantCoeff hjb
    rw [map_mul, constantCoeff_baseToAll] at hc
    have n0 := hAut.2
    rw [hc, norm_mul] at n0
    have n1 : ‖constantCoeff (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (τ a))
        (fun c : Fin n => j ≤ (c : ℕ))).det‖ ≤ 1 :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (hasIntegralCoeffs_det _ fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hτI _).1 _)
    have n2 : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τu)‖ ≤ 1 :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hτuI)
    nlinarith [norm_nonneg (constantCoeff (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (τ a))
        (fun c : Fin n => j ≤ (c : ℕ))).det), norm_nonneg (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τu))]
  · have : h' = h := Subtype.ext hh
    subst this
    exact hτ h'

end

end Desingularization.LogResolution.AnalyticFrames.PolydiscAutomorphismCriterion
