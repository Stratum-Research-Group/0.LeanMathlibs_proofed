import Desingularization.SemistableReduction.LevelSubgroups.ActionLifting
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P)

noncomputable abbrev valuationRing (P : Type u) [NormedField P] [IsUltrametricDist P] := (NormedField.valuation (K := P)).valuationSubring

noncomputable def valuationRingMap : valuationSubring K' →+* valuationRing P where
  toFun a := ⟨((a : K') : P), mem_valuationSubring_iff.2 (norm_valuationSubring_le_one K' a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instIsLocalHomValuationRingMap : IsLocalHom (valuationRingMap K') where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    exact ha

noncomputable def residueFieldMap : Desingularization.NonarchimedeanAnalysis.NormResidueField K' →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.ResidueField.map (valuationRingMap K')

lemma residueFieldMap_residue (a : valuationSubring K') : residueFieldMap K' (IsLocalRing.residue _ a) = residue ((a : K') : P) := by
  rw [residueFieldMap, IsLocalRing.ResidueField.map_residue, ← residue_coe]; rfl

variable {K'} {M : ℕ} {x : Fin M → P} {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))}

noncomputable def residueEval (K' : Subfield P) (x : Fin M → P) : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  eval₂Hom (residueFieldMap K') fun a => residue (x a)

lemma residueEval_reduceIntegral (hI : DescribesIdeal K' x I) (G : MvPolynomial (Fin M) (valuationSubring K')) :
    residueEval K' x (reduceIntegral K' G) = residue (evalIntegral K' x G) := by
  rw [evalIntegral, residue_eval₂ _ ((residueFieldMap K').comp (IsLocalRing.residue _)) (fun c => norm_valuationSubring_le_one K' c)
    (fun c => by simp [residueFieldMap_residue]) x hI.1, residueEval, reduceIntegral, coe_eval₂Hom, eval₂_map]

lemma residueEval_eq_zero_of_mem (hI : DescribesIdeal K' x I) {Gb} (h : Gb ∈ I) : residueEval K' x Gb = 0 := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
  obtain ⟨Gi, rfl, rfl⟩ := exists_integral_of_reduction K' hR
  rw [residueEval_reduceIntegral hI, residue_eq_zero_iff (norm_evalIntegral_le_one K' hI.1 Gi)]
  rwa [evalIntegral_eq_evalCoeffField]

lemma IsLiftModIdeal.residue_eq_residueEval (hI : DescribesIdeal K' x I) {w : P} {W} (h : IsLiftModIdeal K' x I w W) : residue w = residueEval K' x W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have h1 : residueEval K' x W = residueEval K' x (reduceIntegral K' G) := by
    rw [← sub_eq_zero, ← map_sub]; exact residueEval_eq_zero_of_mem hI hGI
  rw [h1, residueEval_reduceIntegral hI]
  exact (residue_eq_of_norm_sub_lt_one (norm_evalIntegral_le_one K' hI.1 G) hw hG).symm
end
section
variable {κ S : Type u} [Field κ] [CommRing S] {m : ℕ}

lemma eval₂_matrixLinearSubstitution (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε : κ →+* S) (v : Fin m → S) (s : S)
    (Q : MvPolynomial (Fin m) κ) :
    Polynomial.eval₂ (eval₂Hom ε v) s (matrixLinearSubstitution γ Q) = eval₂ ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) Q := by
  have key : ((Polynomial.eval₂RingHom (eval₂Hom ε v) s).comp (matrixLinearSubstitution γ).toRingHom :
      MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [matrixLinearSubstitution_C]
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, matrixLinearSubstitution_X,
        Polynomial.coe_eval₂RingHom, coe_eval₂Hom, eval₂_X]
      rw [Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, coe_eval₂Hom, eval₂_X]
      congr 2
      ext c; simp
  exact congrArg (fun f => f Q) key

lemma map_aeval_eq_eval₂ {M : ℕ} (Φ : MvPolynomial (Fin M) κ →+* S) (ε : κ →+* S)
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
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftHypotheses K' x I CC Cb F γ)
  (yt : Fin F.m → CC) (hy : ∀ l, IsLiftModIdeal K' x I (yt l : P) (F.y l))
include H hy

lemma ActionLiftHypotheses.residue_liftedCoeff (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) :
    residue (H.liftedCoeff m z : P) = eval₂ (residueFieldMap K') (fun l => residue (yt l : P)) ((matrixLinearSubstitution γ Q).coeff m) := by
  rw [(H.isLiftModIdeal_liftedCoeff z hz Q hQ m).residue_eq_residueEval H.hI, map_aeval_eq_eval₂ (residueEval K' x) (residueFieldMap K') (fun c => by simp [residueEval])]
  congr 1; funext l; exact ((hy l).residue_eq_residueEval H.hI).symm

lemma ActionLiftHypotheses.residue_sum_liftedCoeff_mul_pow (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsLiftModIdeal K' x I z (aeval F.y Q)) {s : P} (hs : ‖s‖ ≤ 1) (N : ℕ) (hN : (matrixLinearSubstitution γ Q).natDegree < N) :
    residue (∑ m ∈ Finset.range N, (H.liftedCoeff m z : P) * s ^ m) =
      eval₂ (residueFieldMap K') (fun i => ∑ l, (γ i l).eval₂ (residueFieldMap K') (residue s) * residue (yt l : P)) Q := by
  have hD : ∀ m, ‖(H.liftedCoeff m z : P)‖ ≤ 1 := fun m => (H.isLiftModIdeal_liftedCoeff z hz Q hQ m).1
  rw [residue_sum _ _ fun m _ => norm_mul_le_one (hD m) (norm_pow_le_one hs m), ← eval₂_matrixLinearSubstitution,
    Polynomial.eval₂_eq_sum_range' _ hN]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [residue_mul (hD m) (norm_pow_le_one hs m), residue_pow hs, H.residue_liftedCoeff yt hy z hz Q hQ m, coe_eval₂Hom]

theorem ActionLiftHypotheses.residue_apply_basis_of_hasResidueFlowAt (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖) {s : P} (hs : ‖s‖ ≤ 1)
    (hz : HasResidueFlowAt H.liftedCoeff s z) (i : Fin F.m) :
    residue (z (yt i)) = ∑ l, (γ i l).eval₂ (residueFieldMap K') (residue s) * residue (yt l : P) := by
  have hQ : IsLiftModIdeal K' x I (yt i : P) (aeval F.y (X i : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) := by
    rw [aeval_X]; exact hy i
  obtain ⟨M₀, hM₀⟩ := hz (yt i) (hy i).1
  set N := max M₀ ((matrixLinearSubstitution γ (X i : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))).natDegree + 1)
  have h1 := hM₀ N (le_max_left _ _)
  have hS : ‖∑ m ∈ Finset.range N, (H.liftedCoeff m (yt i) : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.isLiftModIdeal_liftedCoeff _ (hy i).1 _ hQ m).1 (norm_pow_le_one hs m)
  rw [(residue_eq_residue_iff ((hle _).trans (hy i).1) hS).2 h1,
    H.residue_sum_liftedCoeff_mul_pow yt hy _ (hy i).1 _ hQ hs N (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), eval₂_X]

lemma ActionLiftHypotheses.exists_lift_residue_eq_eval (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : Desingularization.NonarchimedeanAnalysis.NormResidueField K', ∃ c : CC, IsLiftModIdeal K' x I (c : P) (C q) ∧ residue (z c) = residueFieldMap K' q)
    (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : ∃ c : CC, IsLiftModIdeal K' x I (c : P) (aeval F.y Q) ∧
      residue (z c) = eval₂ (residueFieldMap K') (fun i => residue (z (yt i))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨c, hc, hcz⟩ := hK q
    exact ⟨c, by rwa [aeval_C, MvPolynomial.algebraMap_eq], by rw [hcz, eval₂_C]⟩
  | add p q hp hq =>
    obtain ⟨c, hc, hcz⟩ := hp
    obtain ⟨d, hd, hdz⟩ := hq
    refine ⟨c + d, by push_cast; rw [map_add]; exact hc.add H.hI hd, ?_⟩
    rw [map_add, residue_add ((hle c).trans hc.1) ((hle d).trans hd.1), hcz, hdz, eval₂_add]
  | mul_X p i hp =>
    obtain ⟨c, hc, hcz⟩ := hp
    refine ⟨c * yt i, by push_cast; rw [map_mul, aeval_X]; exact hc.mul H.hI (hy i), ?_⟩
    rw [map_mul, residue_mul ((hle c).trans hc.1) ((hle _).trans (hy i).1), hcz, eval₂_mul, eval₂_X]

theorem ActionLiftHypotheses.hasResidueFlowAt_of_residue_apply_basis (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : Desingularization.NonarchimedeanAnalysis.NormResidueField K', ∃ c : CC, IsLiftModIdeal K' x I (c : P) (C q) ∧ residue (z c) = residueFieldMap K' q) {s : P} (hs : ‖s‖ ≤ 1)
    (hgen : ∀ i, residue (z (yt i)) = ∑ l, (γ i l).eval₂ (residueFieldMap K') (residue s) * residue (yt l : P)) : HasResidueFlowAt H.liftedCoeff s z := by
  intro w hw
  obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one w hw
  refine ⟨(matrixLinearSubstitution γ Q).natDegree + 1, fun N hN => ?_⟩
  obtain ⟨c, hc, hcz⟩ := H.exists_lift_residue_eq_eval yt hy z hle hK Q
  have hS : ‖∑ m ∈ Finset.range N, (H.liftedCoeff m w : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.isLiftModIdeal_liftedCoeff _ hw _ hQ m).1 (norm_pow_le_one hs m)
  refine (residue_eq_residue_iff ((hle w).trans hw) hS).1 ?_
  have hwc : residue (z w) = residue (z c) := by
    refine residue_eq_of_norm_sub_lt_one ((hle w).trans hw) ((hle c).trans hc.1) ?_
    rw [← map_sub]
    exact lt_of_le_of_lt (hle _) (by push_cast; exact hQ.norm_sub_lt_one H.hI hc)
  rw [hwc, hcz, H.residue_sum_liftedCoeff_mul_pow yt hy w hw Q hQ hs N hN]
  congr 1; funext i; exact hgen i
end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
