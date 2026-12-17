import Desingularization.LogResolution.OrthonormalFrames.FrameVector
import Mathlib
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictTaylorProperties T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
include hR hOrthonormalFlag

lemma exists_polynomial_lift_of_mem_adjoin_frameVectorReduction {r : ℕ} (wb : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (frameVectorReduction hR hOrthonormalFlag))) :
    ∃ (W : Fin r → MvPolynomial (Fin M) P) (hW : ∀ i I, (W i).coeff I ∈ T.K' ∧ ‖(W i).coeff I‖ ≤ 1),
      ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (evalAmbient (W i) (fun I => (hW i I).1) (frameVectorAmbient hOrthonormalFlag))) =
        (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin M) (residueSubfield T.K'), MvPolynomial.aeval (frameVectorReduction hR hOrthonormalFlag) Q = wb i := by
    intro i
    have := hwb i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_unitBall_lift_of_residueSubfield T.K' (Q i)
  refine ⟨fun i => MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i), fun i I => ⟨?_, ?_⟩, fun i => ?_⟩
  · rw [MvPolynomial.coeff_map]; exact hQ'K i I
  · rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  · rw [reduction_restrictTaylor_evalAmbient hR (frameVectorAmbient hOrthonormalFlag) (norm_frameVector_le_one hOrthonormalFlag) (frameVectorReduction hR hOrthonormalFlag) (coe_frameVectorReduction_eq_reduction hR hOrthonormalFlag) _
      (fun I => ⟨by rw [MvPolynomial.coeff_map]; exact hQ'K i I,
        by rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _⟩) (Q' i) (Q i) rfl (hQ'r i), hQ i]

lemma norm_evalAmbient_le_one (W : MvPolynomial (Fin M) P) (hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1) :
    ‖(evalAmbient W (fun I => (hW I).1) (frameVectorAmbient hOrthonormalFlag) : P)‖ ≤ 1 := by
  rw [coe_evalAmbient]
  exact norm_eval_le_of_norm_coeff_le (fun a => norm_frameVector_le_one hOrthonormalFlag a) W zero_le_one fun I => (hW I).2

omit hR in
lemma evalAmbient_mem_generatedSubring (W : MvPolynomial (Fin M) P) (hW : ∀ I, W.coeff I ∈ T.K') :
    (evalAmbient W hW (frameVectorAmbient hOrthonormalFlag) : P) ∈ generatedSubring T.toUltrametricSetting := by
  rw [coe_evalAmbient]
  exact eval_mem_generatedSubring W hW _ fun a => frameVector_mem_generatedSubring hOrthonormalFlag a

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictTaylorProperties T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
include hR

lemma exists_lift_of_mem_reductionSubalgebra (G : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (hG : G ∈ reductionSubalgebra hR) :
    ∃ z : T.KK, (z : P) ∈ generatedSubring T.toUltrametricSetting ∧ ‖(z : P)‖ ≤ 1 ∧
      Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor z) = (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  obtain ⟨y, hyA, hy1, hyr⟩ := hG
  obtain ⟨z, hzS, hz⟩ := exists_mem_generatedSubring_norm_sub_lt hyA one_pos
  have hzK : z ∈ T.KK := hR.sub z (mem_adjoinRangeClosure_of_mem_generatedSubring hzS)
  have hz1 : ‖z‖ ≤ 1 := by
    have e : z = (y : P) + (z - y) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_sub_rev]; exact hz.le
  refine ⟨⟨z, hzK⟩, hzS, hz1, ?_⟩
  rw [hyr]
  exact reduction_restrictTaylor_eq_of_norm_sub_lt_one hR hz1 hy1 (by rw [norm_sub_rev]; exact hz)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m}

lemma charP_of_charP_baseField [CharP k p] : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_residueField [hp : Fact p.Prime] [CharP P p] : CharP (Desingularization.NilpotentDerivations.Reduction.residueField P) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = 0 := by push_cast; exact CharP.cast_eq_zero P p
  have h0 : (p : Desingularization.NilpotentDerivations.Reduction.unitBall P) = 0 := Subtype.ext this
  rw [← map_natCast (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)), h0, map_zero]

lemma isFFinite_residueSubfield [hp : Fact p.Prime] [CharP P p] : IsFFinite p (residueSubfield T.K') := by
  classical
  have hopb := T.opb
  let e := Fintype.equivFin (Fin j → Fin p)
  have hmono : ∀ I : Fin j → Fin p, ‖∏ i, ((T.u i : T.K') : P) ^ (I i : ℕ)‖ ≤ 1 := fun I => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((hopb.2 (fun _ => 0) I).2 i)
  have hmK : ∀ I : Fin j → Fin p, ∏ i, ((T.u i : T.K') : P) ^ (I i : ℕ) ∈ T.K' := fun I =>
    Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (T.u i).2 _
  let b : Fin (Fintype.card (Fin j → Fin p)) → residueSubfield T.K' := fun i =>
    ⟨IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) ⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hmono (e.symm i))⟩, residue_mem_residueSubfield _ (hmK _)⟩
  refine ⟨_, b, fun x => ?_⟩
  obtain ⟨a, haK, hax⟩ := mem_residueSubfield.1 x.2
  obtain ⟨c, hc⟩ := hopb.1 ⟨a, haK⟩
  have hc1 : ∀ I, ‖((c I : T.K') : P)‖ ≤ 1 := fun I => by
    have h1 := (hopb.2 c I).1
    rw [← hc] at h1
    have h2 : ‖((c I : T.K') : P)‖ ^ p ≤ 1 := h1.trans (Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one a)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h2
  refine ⟨fun i => ⟨IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) ⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hc1 (e.symm i))⟩,
    residue_mem_residueSubfield _ (c (e.symm i)).2⟩, ?_⟩
  apply Subtype.ext
  have ha : a = ∑ I, (⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hmono I)⟩ : Desingularization.NilpotentDerivations.Reduction.unitBall P) * (⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hc1 I)⟩ : Desingularization.NilpotentDerivations.Reduction.unitBall P) ^ p := by
    apply Subtype.ext
    have := congrArg (fun t : T.K' => (t : P)) hc
    simp only at this
    rw [this]
    push_cast
    rfl
  rw [← hax, ha, map_sum]
  push_cast
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
