import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DistinguishedVarRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.UltrametricPolynomialBounds
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_aeval_le_one (P : Polynomial k) (hP : ∀ n, ‖algebraMap k Ω (P.coeff n)‖ ≤ 1) {x : Ω}
    (hx : ‖x‖ ≤ 1) : ‖Polynomial.aeval x P‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (hP n) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_aeval_sub_le (P : Polynomial k) (hP : ∀ n, ‖algebraMap k Ω (P.coeff n)‖ ≤ 1) {x y : Ω}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖Polynomial.aeval x P - Polynomial.aeval y P‖ ≤ ‖x - y‖ := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree), ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n _ => ?_
  rw [← smul_sub, Algebra.smul_def, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP n)).trans
    (Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.UltrametricPolynomialNorm.norm_pow_sub_pow_le hx hy n)

theorem domainEqUnitBallOfHenselization_of_varsCloseOnBalls (hL : BallPointsInLevelSix (X := X) (Y := Y)) (hU : VarsCloseOnSpecializationBalls (X := X) (Y := Y)) (hB1 : VarsCloseOnGenericBalls (X := X) (Y := Y))
    (hI : PushMapsBallInto (X := X) (Y := Y)) (hO : PushMapsBallOnto (X := X) (Y := Y)) :
    DomainEqUnitBallOfHenselization (X := X) (Y := Y) := by
  intro Z j hj D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk hIF hΘp hGa hGb H₀ hH₀
  have hc : DynamicsHypotheses Z D H₀ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsm, hti, hB, hC, hA, hk, hIF, hΘp, hGa, hGb, hH₀⟩
  obtain ⟨H1, e1⟩ := hL Z j hj D H₀ hc
  obtain ⟨H2, e2⟩ := hU Z j hj D H₀ hc
  obtain ⟨H5, e5⟩ := hI Z j hj D H₀ hc
  obtain ⟨H6, e6⟩ := hO Z j hj D H₀ hc
  classical
  refine ⟨H1 ∪ H2 ∪ H5 ∪ H6, fun c ϑ hTh hn C' hCR hx hC2 hV hX4 hV4 S hS P => ?_⟩
  have hG : IsSpecializationData Z j H₀ c ϑ C' S := ⟨hTh, hCR, hx, hC2, hV, hX4, hV4, hS⟩
  have L := e1 c ϑ C' S hG fun h hh => hn h
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hh)))
  have U := e2 c ϑ C' S hG fun h hh => hn h
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh)))
  have I := e5 c ϑ C' S hG fun h hh => hn h (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have O := e6 c ϑ C' S hG fun h hh => hn h (Finset.mem_union_right _ hh)
  have hbj : ‖Z.b j‖ = ‖Y.u‖ := by
    have h := Z.gauss.1 j; rw [hj, ← nnnorm_distinguishedVar Y] at h; exact congrArg NNReal.toReal h
  have hvs : allVars Z j.succ = Z.b j := by simp [allVars]
  have hu0 : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (distinguishedVar_ne_zero Y)
  have th2 : ∀ s (Q : ChartPoint Z), (D.Θ s Q).2 = Q.2 := by intro s Q; rw [h2]; rfl
  have thi2 : ∀ s (Q : ChartPoint Z), (D.Θi s Q).2 = Q.2 := by intro s Q; rw [h3]; rfl
  have lcΘ : ∀ s (Q : ChartPoint Z), specializedParam Z j c (D.Θ s Q) = specializedParam Z j c Q := by
    intro s Q; unfold specializedParam; rw [th2]
  have lcΘi : ∀ s (Q : ChartPoint Z), specializedParam Z j c (D.Θi s Q) = specializedParam Z j c Q := by
    intro s Q; unfold specializedParam; rw [thi2]
  have levN : ∀ (l : ℕ) (Q : ChartPoint Z), Q ∈ D.Lev l → ∀ i, ‖Q.2 i‖ = ‖allVars Z i‖ := by
    intro l Q hQ; rw [h1] at hQ; exact hQ.2
  have lcsm : ∀ Q : ChartPoint Z, (∀ i, ‖Q.2 i‖ = ‖allVars Z i‖) → specializedParam Z j c Q ∈ D.small := fun Q hQ =>
    (hsm _).2 fun i => nnnorm_div_le_radius Y _ _ (norm_aeval_le_one (c i) (hTh.1 i) (by
      rw [norm_div, hQ j.succ, hQ 0, hvs, hbj]; exact (div_self hu0.ne').le)) (hQ 0)
  have lctiny : ∀ Q : ChartPoint Z, (∀ i, ‖Q.2 i - allVars Z i‖ < ‖allVars Z i‖) →
      specializedParam Z j c Q - specializedParam Z j c (identityPoint Z) ∈ D.tiny := fun Q hQ => (hti _).2 fun i => by
    have hQ0 : ‖Q.2 0 - Y.u‖ < ‖Y.u‖ := hQ 0
    have hQj : ‖Q.2 j.succ - Z.b j‖ < ‖Z.b j‖ := by have := hQ j.succ; rwa [hvs] at this
    have hn0 := Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.UltrametricPolynomialNorm.norm_eq_of_norm_sub_lt hQ0
    have hnj := Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.UltrametricPolynomialNorm.norm_eq_of_norm_sub_lt hQj
    have hxQ : ‖Q.2 j.succ / Q.2 0‖ ≤ 1 := by
      rw [norm_div, hnj, hn0, hbj]; exact (div_self hu0.ne').le
    have hx0 : ‖Z.b j / Y.u‖ ≤ 1 := by rw [norm_div, hbj]; exact (div_self hu0.ne').le
    have hx := Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.UltrametricPolynomialNorm.norm_div_sub_div_lt_one hbj (distinguishedVar_ne_zero Y) hQj hQ0
    have hAB := (norm_aeval_sub_le (c i) (hTh.1 i) hxQ hx0).trans_lt hx
    have hB1' := norm_aeval_le_one (c i) (hTh.1 i) hx0
    have k1 : ‖(Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) - Polynomial.aeval (Z.b j / Y.u) (c i)) / Q.2 0‖₊
        * Y.ru < 1 := by
      rw [← nnnorm_distinguishedVar Y, ← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, norm_div, hn0,
        NNReal.coe_one, div_mul_cancel₀ _ hu0.ne']
      exact hAB
    have k2 := nnnorm_div_sub_div_distinguishedVar_mul_lt_one Y _ _ hB1' hQ0
    have e : (specializedParam Z j c Q - specializedParam Z j c (identityPoint Z)) i =
        (Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) - Polynomial.aeval (Z.b j / Y.u) (c i)) / Q.2 0 +
          (Polynomial.aeval (Z.b j / Y.u) (c i) / Q.2 0 - Polynomial.aeval (Z.b j / Y.u) (c i) / Y.u) := by
      simp only [Pi.sub_apply, specializedParam, identityPoint, hvs]; rw [show allVars Z 0 = Y.u from rfl]; ring
    rw [e]
    calc _ ≤ max ‖(Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) - Polynomial.aeval (Z.b j / Y.u) (c i)) / Q.2 0‖₊
            ‖Polynomial.aeval (Z.b j / Y.u) (c i) / Q.2 0 - Polynomial.aeval (Z.b j / Y.u) (c i) / Y.u‖₊ * Y.ru :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.nnnorm_add_le_max _ _) (by positivity)
      _ < 1 := by rw [max_mul_of_nonneg _ _ (by positivity)]; exact max_lt k1 k2
  have hgen : D.Gen (identityPoint Z) (baseParam Y) := by rw [h7]; exact BallNormStability.isGenericParameter_identityPoint Z
  have hE0 : D.E0 (identityPoint Z) := by
    rw [h5]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have s0sm : baseParam Y ∈ D.small := (hsm _).2 fun i => by
    have : (baseParam Y) i = Y.s' i / Y.u := rfl
    rw [this]; exact nnnorm_div_le_radius Y _ _ (by rw [← coe_nnnorm, nnnorm_letterVar Y i]; simp) rfl
  have uid : ∀ i, ‖(identityPoint Z).2 i‖ = ‖allVars Z i‖ := fun _ => rfl
  let Sp : SpecializationData D (identityPoint Z) :=
    { lc := specializedParam Z j c
      lc_small := fun Q hQ => lcsm Q (levN 1 Q hQ)
      lc_Θ := fun s _ Q _ => lcΘ s Q
      lc_Θi := fun s _ Q _ => lcΘi s Q
      V := (fun Q => D.Θ (specializedParam Z j c Q) Q) '' ballPoints Z C' S
      V_self := ⟨identityPoint Z, ⟨S.val, ⟨fun f => by simp, fun j f _ => by
          simp only [Subalgebra.coe_val, sub_self, map_zero]
          exact (Valuation.pos_iff _).mpr (C'.valIndep.1 j)⟩, fun f z hfz => hfz,
          fun j f hf => by show ‖(f : Ω) - a j‖ < 1; rw [hf, sub_self, norm_zero]; exact one_pos,
          fun j z hz => hz.symm⟩, rfl⟩
      v_lev := by rintro _ ⟨Q, hQ, rfl⟩; exact (L Q hQ).2
      lc_V := by rintro _ ⟨Q, hQ, rfl⟩; rw [lcΘ]; exact lctiny Q (U Q hQ)
      lc_b1 := fun s Q hs hb => lctiny Q (hB1 Z D H₀ hc s Q hs hb)
      c' := baseParam Y - specializedParam Z j c (identityPoint Z)
      c'_small := sub_mem s0sm (lcsm _ uid)
      c'_gen := by rw [add_sub_cancel]; exact hgen
      v_into := by rintro _ ⟨Q, hQ, rfl⟩; exact I Q hQ
      v_onto := fun Q'' h => by obtain ⟨Q, hQ, e⟩ := O Q'' h; exact ⟨_, ⟨Q, hQ, rfl⟩, e⟩ }
  have hds := domainEqImageOfSpecialization _ _ D (identityPoint Z) Sp hE0 (baseParam Y) hgen
  have himg : (fun Q => D.Θi (Sp.lc Q) Q) '' Sp.V = ballPoints Z C' S := by
    have back : ∀ Q ∈ ballPoints Z C' S,
        D.Θi (specializedParam Z j c (D.Θ (specializedParam Z j c Q) Q)) (D.Θ (specializedParam Z j c Q) Q) = Q := by
      intro Q hQ
      have h6 := (L Q hQ).1
      rw [lcΘ]
      exact D.Θi_Θ _ (lcsm Q (levN 6 Q h6)) Q (ThetaDomain.level_subset_of_le D (by norm_num) h6)
    ext P'
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      show D.Θi (specializedParam Z j c _) _ ∈ _
      rw [back Q hQ]
      exact hQ
    · intro hP; exact ⟨_, ⟨P', hP, rfl⟩, back P' hP⟩
  rw [himg] at hds
  show P ∈ D.domain (identityPoint Z) (baseParam Y) ↔ P ∈ ballPoints Z C' S
  rw [← hds]

end PushMapsBall

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
