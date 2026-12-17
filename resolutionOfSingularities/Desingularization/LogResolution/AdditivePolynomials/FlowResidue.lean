import Desingularization.LogResolution.AdditivePolynomials.LiftedAction
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P)

noncomputable abbrev ambientValuationSubring (P : Type u) [NormedField P] [IsUltrametricDist P] := (NormedField.valuation (K := P)).valuationSubring

noncomputable def valuationSubringInclusion : coeffValuationSubring K' →+* ambientValuationSubring P where
  toFun a := ⟨((a : K') : P), mem_valuationSubring_iff_norm_le_one.2 (norm_coeffValuationSubring_le_one K' a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instIsLocalHomValuationSubringInclusion : IsLocalHom (valuationSubringInclusion K') where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    exact ha

noncomputable def residueFieldMapOfSubfield : Desingularization.NonarchimedeanAnalysis.NormResidueField K' →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.ResidueField.map (valuationSubringInclusion K')

lemma residueFieldMapOfSubfield_residue (a : coeffValuationSubring K') : residueFieldMapOfSubfield K' (IsLocalRing.residue _ a) = residueOfNormLeOne ((a : K') : P) := by
  rw [residueFieldMapOfSubfield, IsLocalRing.ResidueField.map_residue, ← residueOfNormLeOne_coe]; rfl

variable {K'} {M : ℕ} {x : Fin M → P} {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))}

noncomputable def residueEvalHom (K' : Subfield P) (x : Fin M → P) : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  eval₂Hom (residueFieldMapOfSubfield K') fun a => residueOfNormLeOne (x a)

lemma residueEvalHom_reduceCoeffs (hI : IsReductionKernelIdeal K' x I) (G : MvPolynomial (Fin M) (coeffValuationSubring K')) :
    residueEvalHom K' x (reduceCoeffs K' G) = residueOfNormLeOne (evalIntegral K' x G) := by
  rw [evalIntegral, residueOfNormLeOne_eval₂ _ ((residueFieldMapOfSubfield K').comp (IsLocalRing.residue _)) (fun c => norm_coeffValuationSubring_le_one K' c)
    (fun c => by simp [residueFieldMapOfSubfield_residue]) x hI.1, residueEvalHom, reduceCoeffs, coe_eval₂Hom, eval₂_map]

lemma residueEvalHom_eq_zero_of_mem (hI : IsReductionKernelIdeal K' x I) {Gb} (h : Gb ∈ I) : residueEvalHom K' x Gb = 0 := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
  obtain ⟨Gi, rfl, rfl⟩ := exists_reduceCoeffs_eq_of_isReduction K' hR
  rw [residueEvalHom_reduceCoeffs hI, residueOfNormLeOne_eq_zero_iff (norm_evalIntegral_le_one K' hI.1 Gi)]
  rwa [evalIntegral_eq_evalCoeffField]

lemma IsCongrLiftModIdeal.residueOfNormLeOne_eq_residueEvalHom (hI : IsReductionKernelIdeal K' x I) {w : P} {W} (h : IsCongrLiftModIdeal K' x I w W) : residueOfNormLeOne w = residueEvalHom K' x W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have h1 : residueEvalHom K' x W = residueEvalHom K' x (reduceCoeffs K' G) := by
    rw [← sub_eq_zero, ← map_sub]; exact residueEvalHom_eq_zero_of_mem hI hGI
  rw [h1, residueEvalHom_reduceCoeffs hI]
  exact (residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_evalIntegral_le_one K' hI.1 G) hw hG).symm
end
section
variable {κ S : Type u} [Field κ] [CommRing S] {m : ℕ}

lemma eval₂_linearSubstOfMatrix (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε : κ →+* S) (v : Fin m → S) (s : S)
    (Q : MvPolynomial (Fin m) κ) :
    Polynomial.eval₂ (eval₂Hom ε v) s (linearSubstOfMatrix γ Q) = eval₂ ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) Q := by
  have key : ((Polynomial.eval₂RingHom (eval₂Hom ε v) s).comp (linearSubstOfMatrix γ).toRingHom :
      MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [linearSubstOfMatrix_C]
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearSubstOfMatrix_X,
        Polynomial.coe_eval₂RingHom, coe_eval₂Hom, eval₂_X]
      rw [Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, coe_eval₂Hom, eval₂_X]
      congr 2
      ext c; simp
  exact congrArg (fun f => f Q) key

lemma map_aeval_eq_eval₂_of_map_C {M : ℕ} (Φ : MvPolynomial (Fin M) κ →+* S) (ε : κ →+* S)
    (hε : ∀ c, Φ (C c) = ε c) (y : Fin m → MvPolynomial (Fin M) κ) (Q : MvPolynomial (Fin m) κ) :
    Φ (aeval y Q) = eval₂ ε (fun l => Φ (y l)) Q := by
  have key : (Φ.comp (aeval y).toRingHom : MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun l => Φ (y l)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq, hε]
    · intro a; simp
  exact congrArg (fun f => f Q) key
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftConditions K' x I CC Cb F γ)
  (yt : Fin F.m → CC) (hy : ∀ l, IsCongrLiftModIdeal K' x I (yt l : P) (F.y l))
include H hy

lemma ActionLiftConditions.residueOfNormLeOne_liftedActionCoeff (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) :
    residueOfNormLeOne (H.liftedActionCoeff m z : P) = eval₂ (residueFieldMapOfSubfield K') (fun l => residueOfNormLeOne (yt l : P)) ((linearSubstOfMatrix γ Q).coeff m) := by
  rw [(H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).residueOfNormLeOne_eq_residueEvalHom H.hI, map_aeval_eq_eval₂_of_map_C (residueEvalHom K' x) (residueFieldMapOfSubfield K') (fun c => by simp [residueEvalHom])]
  congr 1; funext l; exact ((hy l).residueOfNormLeOne_eq_residueEvalHom H.hI).symm

lemma ActionLiftConditions.residueOfNormLeOne_sum_liftedActionCoeff_mul_pow (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) {s : P} (hs : ‖s‖ ≤ 1) (N : ℕ) (hN : (linearSubstOfMatrix γ Q).natDegree < N) :
    residueOfNormLeOne (∑ m ∈ Finset.range N, (H.liftedActionCoeff m z : P) * s ^ m) =
      eval₂ (residueFieldMapOfSubfield K') (fun i => ∑ l, (γ i l).eval₂ (residueFieldMapOfSubfield K') (residueOfNormLeOne s) * residueOfNormLeOne (yt l : P)) Q := by
  have hD : ∀ m, ‖(H.liftedActionCoeff m z : P)‖ ≤ 1 := fun m => (H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).1
  rw [residueOfNormLeOne_sum _ _ fun m _ => norm_mul_le_one (hD m) (norm_pow_le_one hs m), ← eval₂_linearSubstOfMatrix,
    Polynomial.eval₂_eq_sum_range' _ hN]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [residueOfNormLeOne_mul (hD m) (norm_pow_le_one hs m), residueOfNormLeOne_pow hs, H.residueOfNormLeOne_liftedActionCoeff yt hy z hz Q hQ m, coe_eval₂Hom]

theorem ActionLiftConditions.residue_basis_of_isFlowResidue (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖) {s : P} (hs : ‖s‖ ≤ 1)
    (hz : IsFlowResidue H.liftedActionCoeff s z) (i : Fin F.m) :
    residueOfNormLeOne (z (yt i)) = ∑ l, (γ i l).eval₂ (residueFieldMapOfSubfield K') (residueOfNormLeOne s) * residueOfNormLeOne (yt l : P) := by
  have hQ : IsCongrLiftModIdeal K' x I (yt i : P) (aeval F.y (X i : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) := by
    rw [aeval_X]; exact hy i
  obtain ⟨M₀, hM₀⟩ := hz (yt i) (hy i).1
  set N := max M₀ ((linearSubstOfMatrix γ (X i : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))).natDegree + 1)
  have h1 := hM₀ N (le_max_left _ _)
  have hS : ‖∑ m ∈ Finset.range N, (H.liftedActionCoeff m (yt i) : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.isCongrLiftModIdeal_liftedActionCoeff _ (hy i).1 _ hQ m).1 (norm_pow_le_one hs m)
  rw [(residueOfNormLeOne_eq_iff ((hle _).trans (hy i).1) hS).2 h1,
    H.residueOfNormLeOne_sum_liftedActionCoeff_mul_pow yt hy _ (hy i).1 _ hQ hs N (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), eval₂_X]

lemma ActionLiftConditions.exists_lift_residue_eq_eval₂ (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : Desingularization.NonarchimedeanAnalysis.NormResidueField K', ∃ c : CC, IsCongrLiftModIdeal K' x I (c : P) (C q) ∧ residueOfNormLeOne (z c) = residueFieldMapOfSubfield K' q)
    (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : ∃ c : CC, IsCongrLiftModIdeal K' x I (c : P) (aeval F.y Q) ∧
      residueOfNormLeOne (z c) = eval₂ (residueFieldMapOfSubfield K') (fun i => residueOfNormLeOne (z (yt i))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨c, hc, hcz⟩ := hK q
    exact ⟨c, by rwa [aeval_C, MvPolynomial.algebraMap_eq], by rw [hcz, eval₂_C]⟩
  | add p q hp hq =>
    obtain ⟨c, hc, hcz⟩ := hp
    obtain ⟨d, hd, hdz⟩ := hq
    refine ⟨c + d, by push_cast; rw [map_add]; exact hc.add H.hI hd, ?_⟩
    rw [map_add, residueOfNormLeOne_add ((hle c).trans hc.1) ((hle d).trans hd.1), hcz, hdz, eval₂_add]
  | mul_X p i hp =>
    obtain ⟨c, hc, hcz⟩ := hp
    refine ⟨c * yt i, by push_cast; rw [map_mul, aeval_X]; exact hc.mul H.hI (hy i), ?_⟩
    rw [map_mul, residueOfNormLeOne_mul ((hle c).trans hc.1) ((hle _).trans (hy i).1), hcz, eval₂_mul, eval₂_X]

theorem ActionLiftConditions.isFlowResidue_of_residue_basis (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : Desingularization.NonarchimedeanAnalysis.NormResidueField K', ∃ c : CC, IsCongrLiftModIdeal K' x I (c : P) (C q) ∧ residueOfNormLeOne (z c) = residueFieldMapOfSubfield K' q) {s : P} (hs : ‖s‖ ≤ 1)
    (hgen : ∀ i, residueOfNormLeOne (z (yt i)) = ∑ l, (γ i l).eval₂ (residueFieldMapOfSubfield K') (residueOfNormLeOne s) * residueOfNormLeOne (yt l : P)) : IsFlowResidue H.liftedActionCoeff s z := by
  intro w hw
  obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one w hw
  refine ⟨(linearSubstOfMatrix γ Q).natDegree + 1, fun N hN => ?_⟩
  obtain ⟨c, hc, hcz⟩ := H.exists_lift_residue_eq_eval₂ yt hy z hle hK Q
  have hS : ‖∑ m ∈ Finset.range N, (H.liftedActionCoeff m w : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.isCongrLiftModIdeal_liftedActionCoeff _ hw _ hQ m).1 (norm_pow_le_one hs m)
  refine (residueOfNormLeOne_eq_iff ((hle w).trans hw) hS).1 ?_
  have hwc : residueOfNormLeOne (z w) = residueOfNormLeOne (z c) := by
    refine residueOfNormLeOne_eq_of_norm_sub_lt_one ((hle w).trans hw) ((hle c).trans hc.1) ?_
    rw [← map_sub]
    exact lt_of_le_of_lt (hle _) (by push_cast; exact hQ.norm_sub_lt_one H.hI hc)
  rw [hwc, hcz, H.residueOfNormLeOne_sum_liftedActionCoeff_mul_pow yt hy w hw Q hQ hs N hN]
  congr 1; funext i; exact hgen i
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
