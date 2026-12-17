import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormTeichmullerComparison
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerRingHomValuation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FontaineThetaExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_isDistinguished_norm_eq_of_apply_p_pos_lt_one (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hF : SeminormEqEvalZMod V) (hΩ : HasThetaMapExtendingSeminorm p)
    (N : ℕ) (w : MvPolynomial (Fin N) ℤ → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ f, w f ≤ 1)
    (hwp0 : 0 < w (p : _)) (hwp : w (p : _) < 1) :
    ∃ (ξ : WittVector p O) (η : MvPolynomial (Fin N) ℤ →+* UntiltRing V ξ), IsDistinguished V ξ ∧
      ∀ r, untiltRingNorm V ξ (η r) = w r := by
  obtain ⟨Ω, instΩ, nΩ, θ, hn, hn1, hθF, hθw⟩ := hΩ N w hw hw1 hwp0 hwp
  let _ := instΩ
  have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.isDomain_of_perfectCompleteValuation V
  set W := WittVector p (PerfectClosureMvPolynomial p N)
  set x := perfectClosureX p N 0
  have hθp : nΩ (θ (p : W)) = w (p : _) := by
    have h : teichmullerEvalHom p N (p : MvPolynomial (Fin N) ℤ) = (p : W) := map_natCast _ _
    rw [← hθw (p : MvPolynomial (Fin N) ℤ), h]
  have hθx : θ (WittVector.teichmuller p x) = θ (p : W) := by
    rw [map_sub, sub_eq_zero] at hθF; exact hθF.symm
  obtain ⟨τ, hτ⟩ := exists_ringHom_valuation_eq_teichmuller V hF nΩ hn hn1 θ (by rw [hθp]; exact hwp)
  have hτx : V.v (τ x) = w (p : _) := by rw [hτ, hθx, hθp]
  set ξ : WittVector p O := (p : WittVector p O) - WittVector.teichmuller p (τ x) * 1 with hξdef
  have hξ : IsDistinguished V ξ := isDistinguishedSubTeichmuller V (τ x) 1 (by rw [hτx]; exact hwp)
  set θ' : W →+* UntiltRing V ξ := (Ideal.Quotient.mk _).comp (WittVector.map τ) with hθ'
  have hn' := isMulUltrametricSeminorm_untiltRingNorm V hN hξ
  have hθ'T : ∀ b, untiltRingNorm V ξ (θ' (WittVector.teichmuller p b)) = V.v (τ b) := by
    intro b
    rw [hθ', RingHom.comp_apply, WittVector.map_teichmuller, untiltRingNorm_mk V hN hξ, (hN ξ hξ).1]
  refine ⟨ξ, θ'.comp (teichmullerEvalHom p N), hξ, fun g => ?_⟩
  rw [RingHom.comp_apply, ← hθw g]
  set z := teichmullerEvalHom p N g
  let S := wittTeichmullerDecomposition p (R := PerfectClosureMvPolynomial p N)
  let Nn := comapWittVectorNorms p (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.realValuationNorm V) τ
  have hnB : ∀ b, Nn.nB b = (V.v (τ b) : ℝ) := fun b => rfl
  have hnA1 : ∀ a, Nn.nA a ≤ 1 := fun a => wittDigitNorm_le_one (p := p) (V := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.realValuationNorm V) _
  have hSt : ∀ b, S.teich b = WittVector.teichmuller p b := fun b => rfl
  have hSp : S.p = (p : W) := rfl
  have hF0 : S.teich x + S.p * (-1) = -((p : W) - WittVector.teichmuller p x) := by
    rw [hSt, hSp]; ring
  have hθA : ∀ a, (nΩ (θ a) : ℝ) ≤ Nn.nA a :=
    seminorm_le_norm_of_teichmuller_le Nn θ nΩ hn hn1 (fun b => by rw [hSt, hnB, hτ]) (w (p : _))
      (by rw [hSp, hθp]) (by exact_mod_cast hwp)
  have hθ'A : ∀ a, (untiltRingNorm V ξ (θ' a) : ℝ) ≤ Nn.nA a := by
    intro a
    rw [hθ', RingHom.comp_apply, untiltRingNorm_mk V hN hξ]
    apply le_wittDigitNorm
    intro c hc
    have : WittVector.map τ a ∈
        Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
      Ideal.mem_span_pair.mpr (by
        obtain ⟨d, hd⟩ := hc
        exact ⟨d, 0, by rw [hd, zero_mul, add_zero, mul_comm]⟩)
    exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasTeichmullerApproximation.untiltNorm_le_of_mem_span V this
  have hr0 : (0 : ℝ) ≤ w (p : _) := NNReal.coe_nonneg _
  have hr1 : (w (p : _) : ℝ) < 1 := by exact_mod_cast hwp
  have hfx : Nn.nB x ≤ (w (p : _) : ℝ) := by rw [hnB, hτx]
  have huinv : Nn.nA (-1) ≤ 1 := hnA1 _
  have hu : (-1 : W) * (-1) = 1 := by ring
  have hFθ : θ (S.teich x + S.p * (-1)) = 0 := by rw [hF0, map_neg, hθF, neg_zero]
  have hFθ' : θ' (S.teich x + S.p * (-1)) = 0 := by
    rw [hF0, map_neg, neg_eq_zero, hθ', RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_sub,
      map_natCast, WittVector.map_teichmuller, hξdef, mul_one]
    exact Ideal.mem_span_singleton_self _
  have hpθ' : (untiltRingNorm V ξ (θ' S.p) : ℝ) < 1 := by
    rw [hSp, hθ', RingHom.comp_apply, map_natCast, untiltRingNorm_mk V hN hξ]
    exact_mod_cast (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  have hm : ∀ m : ℕ, max (nΩ (θ z) : ℝ) ((w (p : _) : ℝ) ^ m) =
      max (untiltRingNorm V ξ (θ' z) : ℝ) ((w (p : _) : ℝ) ^ m) := by
    intro m
    set c := S.red (S.approximationSeq x (-1) z m)
    have hA1 := sub_teichmuller_reduction_approximationSeq_le Nn θ (fun a => (nΩ a : ℝ)) (fun _ => NNReal.coe_nonneg _)
      (fun a b => by rw [hn.2.2.1, NNReal.coe_mul]) hθA x (-1) (-1) hu huinv _ hr0 hr1 hfx hFθ z
      (hnA1 z) m
    have hA2 := sub_teichmuller_reduction_approximationSeq_le Nn θ' (fun a => (untiltRingNorm V ξ a : ℝ)) (fun _ => NNReal.coe_nonneg _)
      (fun a b => by rw [hn'.2.2.1, NNReal.coe_mul]) hθ'A x (-1) (-1) hu huinv _ hr0 hr1 hfx hFθ' z
      (hnA1 z) m
    have hC1 : (nΩ (θ (S.teich c)) : ℝ) = Nn.nB c := by rw [hnB, hSt, hτ]
    have hC2 : (untiltRingNorm V ξ (θ' (S.teich c)) : ℝ) = Nn.nB c := by rw [hnB, hSt, hθ'T]
    have hC0 : 0 ≤ Nn.nB c := by rw [hnB]; exact NNReal.coe_nonneg _
    have ht : (0 : ℝ) ≤ (w (p : _) : ℝ) ^ m := pow_nonneg hr0 m
    have hA1' : (nΩ (θ z - θ (S.teich c)) : ℝ) ≤
        (nΩ (θ S.p) : ℝ) * max (Nn.nB c) ((w (p : _) : ℝ) ^ m) := hA1
    have hA2' : (untiltRingNorm V ξ (θ' z - θ' (S.teich c)) : ℝ) ≤
        (untiltRingNorm V ξ (θ' S.p) : ℝ) * max (Nn.nB c) ((w (p : _) : ℝ) ^ m) := hA2
    have s1 := seminorm_le_max_sub_and_le_max_sub hn (θ z) (θ (S.teich c))
    have s2 := seminorm_le_max_sub_and_le_max_sub hn' (θ' z) (θ' (S.teich c))
    rw [hC1] at s1
    rw [hC2] at s2
    have hpθ : (nΩ (θ S.p) : ℝ) < 1 := by rw [hSp, hθp]; exact hr1
    have e1 := max_eq_max_of_ultrametric_bounds s1.1 s1.2 hA1' hpθ hC0 ht
    have e2 := max_eq_max_of_ultrametric_bounds s2.1 s2.2 hA2' hpθ' hC0 ht
    rw [e1, e2]
  have := eq_of_forall_max_pow_eq (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hr1 hm
  exact_mod_cast this.symm

theorem omegaTheta_of_omegaRoots_of_fontaineTheta (p : ℕ) [Fact p.Prime] (hR : HasCompleteExtensionWithCompatibleRoots p) (hT : HasFontaineTheta p) :
    HasThetaMapExtendingSeminorm p := by
  intro N w hw hw1 hwp0 hwp
  obtain ⟨Ω, instΩ, nΩ, ι, π, y, hn, hn1, hι, hc, hπ0, hπ, hy0, hy⟩ := hR N w hw hw1 hwp0 hwp
  let _ := instΩ
  obtain ⟨θ, hθx, hθy⟩ := hT N Ω hc π y hπ hy
  have hcomp : θ.comp (teichmullerEvalHom p N) = ι := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro i
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hθy, hy0]
  refine ⟨Ω, instΩ, nΩ, θ, hn, hn1, ?_, fun g => ?_⟩
  · rw [map_sub, map_natCast, hθx, hπ0, sub_self]
  · rw [← RingHom.comp_apply, hcomp, hι]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm
