import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedComposition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteredEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction

section
variable {σ : Type} {P : Type u} [NormedField P]

lemma exists_max_coeff_restrict {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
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

lemma summable_restrict [IsUltrametricDist P] [CompleteSpace P] {c : MvPowerSeries σ P} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c)
    {a : σ → P} (ha : ∀ b, ‖a b‖ ≤ 1) : Summable fun I => coeff I c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I := by
  refine summable_of_finite_ge fun ε hε => (hc ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  refine hI.trans ?_
  rw [norm_mul]
  have := norm_monomial_le zero_le_one ha I
  rw [one_pow] at this
  exact mul_le_of_le_one_right (norm_nonneg _) this
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def restrictionHom (T : AffineSemistableModels.LiftedReductionData p η n n' j m)
    (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) : T.KK →+* GlobalFrames.series m P :=
  RingHom.mk' { toFun := T.restriction
                map_one' := by
                  rw [hK 1 (by rw [OneMemClass.coe_one]; exact T.K'.one_mem)]; simp
                map_mul' := fun x y => (hadd x y).2 } fun x y => (hadd x y).1

lemma residueHom_apply (T : AffineSemistableModels.LiftedReductionData p η n n' j m)
    (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) (x : T.KK) : restrictionHom T hadd hK x = T.restriction x := rfl

lemma span_restrict (T : AffineSemistableModels.LiftedReductionData p η n n' j m)
    (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) (f : GlobalFrames.series m P)
    (hf : f ∈ Submodule.span T.K' (Set.range T.H.ex)) :
    ∃ z : T.KK, z.1 ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) ∧ T.restriction z = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact ⟨⟨η h.1, T.L_le h.1⟩, Subring.subset_closure (Or.inr ⟨h.1, rfl⟩), T.lift_L h.1⟩
  | zero => exact ⟨0, Subring.zero_mem _, by rw [← residueHom_apply T hadd hK, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Subring.add_mem _ ha hb, (hadd a b).1⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨⟨c.1, T.le₂ c.2⟩ * a, Subring.mul_mem _ (Subring.subset_closure (Or.inl c.2)) ha, ?_⟩
    rw [(hadd _ _).2, hK _ c.2]
    show _ = (c : P) • T.restriction a
    rw [smul_eq_C_mul]

lemma restrict_polynomial (T : AffineSemistableModels.LiftedReductionData p η n n' j m)
    (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y)
    (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) {M : ℕ} (xK : Fin M → T.KK)
    (G : MvPolynomial (Fin M) P) (hG : ∀ I, G.coeff I ∈ T.K') :
    ∃ w : T.KK, T.restriction w = MvPolynomial.aeval (fun b => T.restriction (xK b)) G ∧
      (w : P) = MvPolynomial.eval (fun b => (xK b : P)) G := by
  classical
  refine ⟨∑ α ∈ G.support, ⟨G.coeff α, T.le₂ (hG α)⟩ * ∏ b, xK b ^ α b, ?_, ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← residueHom_apply T hadd hK, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, residueHom_apply]
    rw [hK _ (hG α)]
    rfl
  · rw [MvPolynomial.eval_eq']
    push_cast
    rfl

theorem exists_approximation {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
    (T : AffineSemistableModels.LiftedReductionData p η n n' j m) (F : AffineSemistableModels.OrthogonalFrame T.toReductionSetting)
    (hres : (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
      (∀ x, IsBounded (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ supNorm (T.restriction x) = ‖x‖) ∧
      (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK) ∧
      ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x))
    (xK : Fin F.M → T.KK) (hxK : ∀ b, (xK b : P) = F.x b) :
    ∃ y : Fin m → GlobalFrames.series m P, (∀ l, IntegralityCondition (y l)) ∧
      (∀ (G : MvPolynomial (Fin m) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖) ∧
      ∀ l, ∃ G : MvPolynomial (Fin F.M) P, (∀ I, G.coeff I ∈ T.K' ∧ ‖G.coeff I‖ ≤ 1) ∧
        ∀ I, ‖coeff I (y l - MvPolynomial.aeval (fun b => T.restriction (xK b)) G)‖ < 1 := by
  classical
  obtain ⟨y, hy, hind⟩ := T.indep
  have : CompleteSpace P := HullDynamics.HullPoints.completeSpace_of_sphericallyComplete T.big.sph
  obtain ⟨hadd, hnorm, hK, -, hAA⟩ := hres
  choose z hzS hz using fun l => span_restrict T hadd hK (y l) (hy l).1
  have hzA : ∀ l, (z l : P) ∈ T.toReductionSetting.ambientAlgebra := fun l => subset_closure (hzS l)
  have hyR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (y l) := fun l => by rw [← hz l]; exact hAA _ (hzA l)
  refine ⟨y, fun l => (hy l).2, fun G I => ?_, fun l => ?_⟩
  · obtain ⟨I', hI'⟩ := exists_max_coeff_restrict (HullDynamics.HullPoints.isRestricted_aeval hyR G)
    exact ⟨I', (hind G I).trans (supNorm_le (norm_nonneg _) hI')⟩
  have hzle : ‖(z l : P)‖ ≤ 1 := by
    have h1 := (hnorm (z l)).2.2
    rw [hz l] at h1
    calc ‖(z l : P)‖ = ‖z l‖ := rfl
      _ = supNorm (y l) := h1.symm
      _ ≤ 1 := supNorm_le zero_le_one (hy l).2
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
  obtain ⟨w, hw, hwP⟩ := restrict_polynomial T hadd hK xK G fun I => (hGK I).1
  have hx1 : ∀ b, ‖F.x b‖ ≤ 1 := F.x_le
  have htail : ‖(z l : P) - w‖ ≤ 1 / 2 := by
    have e1 : (w : P) = ∑' I, G.coeff I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial F.x I := by
      rw [hwP, show (fun b => (xK b : P)) = F.x from funext hxK, show MvPolynomial.eval F.x G = MvPolynomial.aeval F.x G from rfl,
        ← evalAt_coe, eval_eq_tsum]
      simp only [MvPolynomial.coeff_coe]
    rw [← hcx, eval_eq_tsum, e1, ← (summable_restrict hcR hx1).tsum_sub
      (summable_of_ne_finset_zero (s := G.support) fun I hI => by
        rw [MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
    refine norm_tsum_le_of_le (by norm_num) fun J => ?_
    rw [← sub_mul, norm_mul, hGc]
    have hm := norm_monomial_le zero_le_one hx1 J
    rw [one_pow] at hm
    split_ifs with hJ
    · simp
    · have : ‖coeff J c‖ < 1 / 2 := by
        by_contra h; exact hJ (by rw [hS, Set.Finite.mem_toFinset]; exact not_lt.1 h)
      rw [sub_zero]
      exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans this.le
  rw [← hz l, ← hw, ← residueHom_apply T hadd hK, ← residueHom_apply T hadd hK, ← map_sub, residueHom_apply]
  calc ‖coeff I (T.restriction (z l - w))‖ ≤ supNorm (T.restriction (z l - w)) := norm_coeff_le_supNorm (hnorm _).1 I
    _ = ‖((z l - w : T.KK) : P)‖ := by rw [(hnorm _).2.2]; rfl
    _ ≤ 1 / 2 := by rw [AddSubgroupClass.coe_sub]; exact htail
    _ < 1 := by norm_num

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PlaneLineRestriction
