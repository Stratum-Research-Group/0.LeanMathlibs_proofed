import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation
import Desingularization.CompleteValuedFields.TranslateSubst
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section
variable {σ : Type} {P : Type u} [NormedField P]

lemma exists_forall_norm_coeff_le {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ I', ∀ I, ‖coeff I f‖ ≤ ‖coeff I' f‖ := by
  classical
  by_cases h0 : ∀ I, coeff I f = 0
  · exact ⟨0, fun I => by rw [h0 I, norm_zero]; exact norm_nonneg _⟩
  push Not at h0
  obtain ⟨I0, hI0⟩ := h0
  have hε : 0 < ‖coeff I0 f‖ := norm_pos_iff.2 hI0
  have hfin := hf _ hε
  obtain ⟨I', -, hmax⟩ := hfin.toFinset.exists_max_image (fun I => ‖coeff I f‖)
    ⟨I0, by simp⟩
  refine ⟨I', fun I => ?_⟩
  by_cases hI : ‖coeff I0 f‖ ≤ ‖coeff I f‖
  · exact hmax I (by simpa using hI)
  · push Not at hI
    exact hI.le.trans (hmax I0 (by simp))

lemma summable_coeff_mul_monomialEval_of_isRestricted [IsUltrametricDist P] [CompleteSpace P] {c : MvPowerSeries σ P} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    {a : σ → P} (ha : ∀ b, ‖a b‖ ≤ 1) : Summable fun I => coeff I c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hc ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  refine hI.trans ?_
  rw [norm_mul]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I
  rw [one_pow] at this
  exact mul_le_of_le_one_right (norm_nonneg _) this
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def restrictTaylorHomOfMapAddMul (T : DeckTransformations.SettingWithHull p η n n' j m)
    (hadd : ∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
  RingHom.mk' { toFun := T.restrictTaylor
                map_one' := by
                  rw [hK 1 (by rw [OneMemClass.coe_one]; exact T.K'.one_mem)]; simp
                map_mul' := fun x y => (hadd x y).2 } fun x y => (hadd x y).1

lemma homOfMapAddMul_apply (T : DeckTransformations.SettingWithHull p η n n' j m)
    (hadd : ∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) (x : T.KK) : restrictTaylorHomOfMapAddMul T hadd hK x = T.restrictTaylor x := rfl

lemma exists_mem_closure_restrictTaylor_eq_of_mem_span (T : DeckTransformations.SettingWithHull p η n n' j m)
    (hadd : ∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) :
    ∃ z : T.KK, z.1 ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) ∧ T.restrictTaylor z = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact ⟨⟨η h.1, T.L_le h.1⟩, Subring.subset_closure (Or.inr ⟨h.1, rfl⟩), T.lift_L h.1⟩
  | zero => exact ⟨0, Subring.zero_mem _, by rw [← homOfMapAddMul_apply T hadd hK, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Subring.add_mem _ ha hb, (hadd a b).1⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨⟨c.1, T.le₂ c.2⟩ * a, Subring.mul_mem _ (Subring.subset_closure (Or.inl c.2)) ha, ?_⟩
    rw [(hadd _ _).2, hK _ c.2]
    show _ = (c : P) • T.restrictTaylor a
    rw [smul_eq_C_mul]

lemma exists_map_eq_aeval_of_coeff_mem_coeffField (T : DeckTransformations.SettingWithHull p η n n' j m)
    (hadd : ∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) {M : ℕ} (xK : Fin M → T.KK)
    (G : MvPolynomial (Fin M) P) (hG : ∀ I, G.coeff I ∈ T.K') :
    ∃ w : T.KK, T.restrictTaylor w = MvPolynomial.aeval (fun b => T.restrictTaylor (xK b)) G ∧
      (w : P) = MvPolynomial.eval (fun b => (xK b : P)) G := by
  classical
  refine ⟨∑ α ∈ G.support, ⟨G.coeff α, T.le₂ (hG α)⟩ * ∏ b, xK b ^ α b, ?_, ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← homOfMapAddMul_apply T hadd hK, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, homOfMapAddMul_apply]
    rw [hK _ (hG α)]
    rfl
  · rw [MvPolynomial.eval_eq']
    push_cast
    rfl

theorem exists_coeffNormLeOne_independent_approx_basis {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
    (T : DeckTransformations.SettingWithHull p η n n' j m) (F : DeckTransformations.OrthonormalFlagFrame T.toUltrametricSetting)
    (hres : (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
      (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖) ∧
      (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
      ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x))
    (xK : Fin F.M → T.KK) (hxK : ∀ b, (xK b : P) = F.x b) :
    ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, CoeffNormLeOne (y l)) ∧
      (∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖) ∧
      ∀ l, ∃ G : MvPolynomial (Fin F.M) P, (∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1) ∧
        ∀ I, ‖coeff I (y l - MvPolynomial.aeval (fun b => T.restrictTaylor (xK b)) G)‖ < 1 := by
  classical
  obtain ⟨y, hy, hind⟩ := T.indep
  have : CompleteSpace P := FiberSystems.TranslationComposition.completeSpace_of_sphericallyComplete T.big.sph
  obtain ⟨hadd, hnorm, hK, -, hAA⟩ := hres
  choose z hzS hz using fun l => exists_mem_closure_restrictTaylor_eq_of_mem_span T hadd hK (y l) (hy l).1
  have hzA : ∀ l, (z l : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := fun l => subset_closure (hzS l)
  have hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l) := fun l => by rw [← hz l]; exact hAA _ (hzA l)
  refine ⟨y, fun l => (hy l).2, fun G I => ?_, fun l => ?_⟩
  · obtain ⟨I', hI'⟩ := exists_forall_norm_coeff_le (FiberSystems.TranslationComposition.isRestricted_aeval hyR G)
    exact ⟨I', (hind G I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hI')⟩
  have hzle : ‖(z l : P)‖ ≤ 1 := by
    have h1 := (hnorm (z l)).2.2
    rw [hz l] at h1
    calc ‖(z l : P)‖ = ‖z l‖ := rfl
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (y l) := h1.symm
      _ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hy l).2
  obtain ⟨c, hcR, hcK, hcx⟩ := F.aff _ (hzA l)
  set S := (hcR (1 / 2) (by norm_num)).toFinset with hS
  set G : MvPolynomial (Fin F.M) P := ∑ I ∈ S, MvPolynomial.monomial I (coeff I c) with hGdef
  have hGc : ∀ I, G.coeff I = if I ∈ S then coeff I c else 0 := by
    intro I
    rw [hGdef, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hGK : ∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1 := fun I => by
    rw [hGc]; split_ifs
    · exact ⟨(hcK I).1, (hcK I).2.trans hzle⟩
    · exact ⟨T.K'.zero_mem, by simp⟩
  refine ⟨G, hGK, fun I => ?_⟩
  obtain ⟨w, hw, hwP⟩ := exists_map_eq_aeval_of_coeff_mem_coeffField T hadd hK xK G fun I => (hGK I).1
  have hx1 : ∀ b, ‖F.x b‖ ≤ 1 := F.x_le
  have htail : ‖(z l : P) - w‖ ≤ 1 / 2 := by
    have e1 : (w : P) = ∑' I, G.coeff I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval F.x I := by
      rw [hwP, show (fun b => (xK b : P)) = F.x from funext hxK, show MvPolynomial.eval F.x G = MvPolynomial.aeval F.x G from rfl,
        ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
      simp only [MvPolynomial.coeff_coe]
    rw [← hcx, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, e1, ← (summable_coeff_mul_monomialEval_of_isRestricted hcR hx1).tsum_sub
      (summable_of_ne_finset_zero (s := G.support) fun I hI => by
        rw [MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num) fun J => ?_
    rw [← sub_mul, norm_mul, hGc]
    have hm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hx1 J
    rw [one_pow] at hm
    split_ifs with hJ
    · simp
    · have : ‖coeff J c‖ < 1 / 2 := by
        by_contra h; exact hJ (by rw [hS, Set.Finite.mem_toFinset]; exact not_lt.1 h)
      rw [sub_zero]
      exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans this.le
  rw [← hz l, ← hw, ← homOfMapAddMul_apply T hadd hK, ← homOfMapAddMul_apply T hadd hK, ← map_sub, homOfMapAddMul_apply]
  calc ‖coeff I (T.restrictTaylor (z l - w))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor (z l - w)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hnorm _).1 I
    _ = ‖((z l - w : T.KK) : P)‖ := by rw [(hnorm _).2.2]; rfl
    _ ≤ 1 / 2 := by rw [AddSubgroupClass.coe_sub]; exact htail
    _ < 1 := by norm_num

end
end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution
