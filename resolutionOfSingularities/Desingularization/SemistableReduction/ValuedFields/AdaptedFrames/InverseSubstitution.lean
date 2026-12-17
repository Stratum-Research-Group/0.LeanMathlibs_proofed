import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ZetaSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeparatingTranscendenceBasis
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {p n : ℕ}

lemma contracts_of_constantCoeff_eq_zero {L : Type u} [Field L] [Algebra k L] {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}
    (h : IsValuationCompatible p η Φ) : HullDynamics.IsContraction (⊥ : IntermediateField k L) η Φ := by
  refine ⟨h.const, h.contr, ?_⟩
  intro b hb
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
  rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

lemma mapAlg_id (f : MvPowerSeries (Fin n) P) : map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := by
  ext I
  simp

lemma isIntegral_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (series n P))
    (h : ∀ a b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (M a b)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral M.det := by
  let N : Matrix ι ι (SeriesComposition.integralSubring n P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have e : M.det = (SeriesComposition.integralSubring n P).subtype N.det := by
    rw [RingHom.map_det]
    rfl
  rw [e]
  exact (N.det).2

lemma det_linearPart_ne_zero {j : ℕ} {β : Fin j → series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) :
    (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0 := by
  have h1 := h.1
  unfold jacobian at h1
  rw [RingHom.map_det] at h1
  convert h1 using 2
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_pderiv]
  simp

end

section
variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_inverse_subst (hVC : HullDynamics.valuationCompatibleFiber k p) (hFH : HullDynamics.fiberHom k) [Algebra.EssFiniteType k K] (η : K →ₐ[k] P)
    {n : ℕ} (t : Fin n → K) (j : ℕ) (hj : j ≤ n) (hP : LargeAction k P) (ht : IsSeparatingBasis k t)
    (S S' : ChartPredatum p η t j) (hM : S'.M = S.M) :
    ∃ (τ : Fin n → series n P) (τu : Fin j → series j P), IsAutomorphism τ ∧ IsAutomorphism τu ∧
    (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = chartLift hj (τu m)) ∧
    ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S.Φ h) := by
  have : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hp1 : 1 < p := hp.out.one_lt
  obtain ⟨x, hx, hxt⟩ := exists_separatingTranscendenceBasis (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hfib : HullDynamics.IsFibration ⊥ x (η.comp S.M.val) S.Φ := (hVC S.M P n _ S.Φ S.vc).1 x hx
  have hCN : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun a => S.Φ (x a)) :=
    (hFH S.M P n ⊥ x (η.comp S.M.val) S.Φ hP (relativeSeparableClosure_eq_bot hx) hfib).1
  have hdet := det_linearPart_ne_zero (jacobian_lowerBlock S hj x hxt hCN)
  obtain ⟨M', a', pm', bm', Φ', vc', base'⟩ := S'
  dsimp only at hM ⊢
  subst hM
  set S₂ : ChartPredatum p η t j := ⟨S.M, a', pm', bm', Φ', vc', base'⟩ with hS₂
  have hfib' : HullDynamics.IsFibration ⊥ x (η.comp S.M.val) Φ' := (hVC S.M P n _ Φ' vc').1 x hx
  obtain ⟨τ, hτI, hτ⟩ := hfib.univ P (AlgHom.id k P) (fun _ => rfl) (Fin n) Φ'
    (by rw [AlgHom.id_comp]; exact contracts_of_constantCoeff_eq_zero vc')
  obtain ⟨τ', hτ'I, hτ'⟩ := hfib'.univ P (AlgHom.id k P) (fun _ => rfl) (Fin n) S.Φ
    (by rw [AlgHom.id_comp]; exact contracts_of_constantCoeff_eq_zero S.vc)
  simp only [mapAlg_id] at hτ hτ'
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero fun m => (hτI m).2
  have hs' : HasSubst τ' := hasSubst_of_constantCoeff_zero fun m => (hτ'I m).2
  have hfix1 : ∀ m, subst τ' (τ m) = X m := eq_X_of_subst_eq_self S.vc hp1 _
    (fun m => constantCoeff_subst_eq_zero hs' (fun l => (hτ'I l).2) (hτI m).2)
    (fun h => by rw [← subst_comp_subst_apply hs hs', ← hτ, ← hτ'])
  have hfix2 : ∀ m, subst τ (τ' m) = X m := eq_X_of_subst_eq_self vc' hp1 _
    (fun m => constantCoeff_subst_eq_zero hs (fun l => (hτI l).2) (hτ'I m).2)
    (fun h => by rw [← subst_comp_subst_apply hs' hs, ← hτ', ← hτ])
  have hAut : IsAutomorphism τ := isAutomorphism_of_comp (fun m => hτ'I m) (fun m => hτI m) hfix2
  have hbase : ∀ i, subst τ (subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (beta S hj i)) = subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P))
      (beta S₂ hj i) := fun i => by
    have e1 := phi_apply_zero S hj i
    have e2 := phi_apply_zero S₂ hj i
    unfold chartLift at e1 e2
    rw [← e1, ← hτ]
    exact e2
  set τu : Fin j → series j P := fun i => subst (rho (P := P) hj) (τ (Fin.castLE hj i)) with hτu
  have hτup : ∀ i, τ (Fin.castLE hj i) = chartLift hj (τu i) := fun i =>
    base_of_subst hj (beta S hj) (beta S₂ hj) hdet τ (fun m => (hτI m).2) hbase i
  have hτuI : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τu i) := fun i d => by
    rw [← coeff_shift_map hj, ← hτup]; exact (hτI _).1 _
  have hτu0 : ∀ i, constantCoeff (τu i) = 0 := fun i => by
    rw [← constantCoeff_shift hj, ← hτup]; exact (hτI _).2
  refine ⟨τ, τu, hAut, ⟨fun i => ⟨hτuI i, by rw [hτu0 i, norm_zero]; exact zero_lt_one⟩, ?_⟩,
    fun m => (hτI m).2, hτup, fun h h' hh => ?_⟩
  · have hjb := jacobian_fromBlocks hj τ τu hτup
    have hc := congrArg constantCoeff hjb
    rw [map_mul, constantCoeff_shift] at hc
    have n0 := hAut.2
    rw [hc, norm_mul] at n0
    have n1 : ‖constantCoeff (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (τ a))
        (fun c : Fin n => j ≤ (c : ℕ))).det‖ ≤ 1 :=
      SeriesComposition.norm_constantCoeff_le_of_isIntegral (isIntegral_det _ fun a b => SeriesComposition.isIntegral_pderiv (hτI _).1 _)
    have n2 : ‖constantCoeff (jacobian τu)‖ ≤ 1 :=
      SeriesComposition.norm_constantCoeff_le_of_isIntegral (SeriesComposition.isIntegral_jacobian hτuI)
    nlinarith [norm_nonneg (constantCoeff (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (τ a))
        (fun c : Fin n => j ≤ (c : ℕ))).det), norm_nonneg (constantCoeff (jacobian τu))]
  · have e : h' = h := Subtype.ext hh
    subst e
    exact hτ h'

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison
