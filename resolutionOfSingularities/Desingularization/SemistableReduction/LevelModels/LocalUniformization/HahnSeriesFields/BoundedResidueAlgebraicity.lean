import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem aeval_cons_eq_eval_map_finSuccEquiv {s : ℕ} (P : MvPolynomial (Fin (s + 1)) k) (e : Ω) (W : Fin s → Ω) :
    MvPolynomial.aeval (Fin.cons e W) P =
      ((MvPolynomial.finSuccEquiv k s P).map (MvPolynomial.aeval W).toRingHom).eval e := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, eval_mul, hp, MvPolynomial.aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem restrictValuation_apply (z : K) : restrictValuation (ValuationAtlases.normValuation Ω) K z = ValuationAtlases.normValuation Ω (z : Ω) := rfl

theorem powerNormOneUpToMonomial_of_bddAbove
    (hA : BddAbove {m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation (ValuationAtlases.normValuation Ω) K) x})
    (C : ValuationChart (ValuationAtlases.normValuation Ω) K) : PowerNormOneUpToMonomial C := by
  intro f hfK hf
  by_contra hno
  push Not at hno
  have hxK : ∀ i, C.x i ∈ K := fun i => mem_field_of_mem_ring C (C.x_mem i).1
  set xs : Fin (C.r + 1) → K := Fin.snoc (fun i => (⟨C.x i, hxK i⟩ : K)) ⟨f, hfK⟩ with hxs
  have hval : ∀ (m : ℕ) (a : Fin C.r → ℤ) (γ : k),
      ValuationAtlases.normValuation Ω (algebraMap k Ω γ * f ^ m * ∏ i, C.x i ^ a i) =
        ValuationAtlases.normValuation Ω (algebraMap k Ω γ) * (ValuationAtlases.normValuation Ω f ^ m * ∏ i, ValuationAtlases.normValuation Ω (C.x i) ^ a i) := by
    intro m a γ; simp [map_mul, map_pow, map_prod, map_zpow₀, mul_assoc]
  have hind : ValuesMulIndependent k (restrictValuation (ValuationAtlases.normValuation Ω) K) xs := by
    refine ⟨fun i => ?_, fun a γ hγ ha => ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        simp only [xs, Fin.snoc_last]
        exact fun h => hf (congrArg Subtype.val h)
      | cast i =>
        simp only [xs, Fin.snoc_castSucc]
        exact fun h => C.valIndep.1 i (congrArg Subtype.val h)
    · rw [Fin.prod_univ_castSucc] at ha
      simp only [xs, Fin.snoc_castSucc, Fin.snoc_last, restrictValuation_apply] at ha
      change _ = ValuationAtlases.normValuation Ω (algebraMap k Ω γ) at ha
      have hγ0 : ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hγ)
      set c := a (Fin.last C.r)
      rcases lt_trichotomy c 0 with hc | hc | hc
      · exfalso
        refine hno (-c).toNat (by omega) (fun i => -a (Fin.castSucc i)) γ hγ (normValuation_eq_one_iff.1 ?_)
        rw [hval]
        have e1 : ValuationAtlases.normValuation Ω f ^ (-c).toNat = (ValuationAtlases.normValuation Ω f ^ c)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
        rw [e1]
        simp only [zpow_neg]
        rw [Finset.prod_inv_distrib, ← mul_inv, mul_comm (ValuationAtlases.normValuation Ω f ^ c), ha, mul_inv_cancel₀ hγ0]
      · have h1 := C.valIndep.2 _ γ hγ (by rw [hc, zpow_zero, mul_one] at ha; exact ha)
        funext i
        induction i using Fin.lastCases with
        | last => exact hc
        | cast i => exact congrFun h1 i
      · exfalso
        refine hno c.toNat (by omega) (fun i => a (Fin.castSucc i)) γ⁻¹ (inv_ne_zero hγ) (normValuation_eq_one_iff.1 ?_)
        rw [hval]
        have e1 : ValuationAtlases.normValuation Ω f ^ c.toNat = ValuationAtlases.normValuation Ω f ^ c := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hc.le]
        rw [e1, mul_comm (ValuationAtlases.normValuation Ω f ^ c), ha, map_inv₀, map_inv₀, inv_mul_cancel₀ hγ0]
  have hmem : C.r + 1 ∈ {m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation (ValuationAtlases.normValuation Ω) K) x} := ⟨xs, hind⟩
  have := le_csSup hA hmem
  rw [← rationalRank, ← C.r_eq] at this
  omega

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} [IsAlgClosed Ω]

theorem aeval_mem_adjoin_range_of_norm_coeff_le_one {σ : Type*} (W : σ → Ω) (g : MvPolynomial σ k)
    (hg : ∀ d, ‖algebraMap k Ω (g.coeff d)‖ ≤ 1) :
    MvPolynomial.aeval W g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) (Set.range W) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
  exact Subalgebra.algebraMap_mem _ (⟨g.coeff d, normValuation_le_one_iff.2 (hg d)⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω))

theorem norm_aeval_lt_one_of_norm_coeff_lt_one {σ : Type*} {W : σ → Ω} (hW : ∀ l, ‖W l‖ ≤ 1) (g : MvPolynomial σ k)
    (hg : ∀ d, ‖algebraMap k Ω (g.coeff d)‖ < 1) : ‖MvPolynomial.aeval W g‖ < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine norm_sum_lt_of_forall_norm_lt _ _ zero_lt_one fun d _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt (hg d)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hW i)

theorem residueAlgebraicOverResidueCoords_of_bddAbove
    (hB : BddAbove {m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k (restrictValuation (ValuationAtlases.normValuation Ω) K) W})
    (C : ValuationChart (ValuationAtlases.normValuation Ω) K) : ResidueAlgebraicOverResidueCoords C := by
  classical
  intro e heK he
  have hW1 : ∀ l, ‖C.W l‖ ≤ 1 := fun l => norm_le_one_of_mem_ring C (C.W_mem l)
  set Ws : Fin (C.s + 1) → K := Fin.cons ⟨e, heK⟩ (residueCoordInField C) with hWs
  have hcoe : (fun i => (Ws i : Ω)) = Fin.cons e C.W := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ l => rfl
  have hnot : ¬ ResiduesAlgebraicIndependent k (restrictValuation (ValuationAtlases.normValuation Ω) K) Ws := fun hind => by
    have hmem : C.s + 1 ∈ {m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k (restrictValuation (ValuationAtlases.normValuation Ω) K) W} := ⟨Ws, hind⟩
    have := le_csSup hB hmem
    rw [← residueTrdeg, ← C.s_eq] at this
    omega
  have hnot' : ¬ ∀ P : MvPolynomial (Fin (C.s + 1)) k, (∀ d, ‖algebraMap k Ω (P.coeff d)‖ ≤ 1) →
      (∃ d, ‖algebraMap k Ω (P.coeff d)‖ = 1) → ‖MvPolynomial.aeval (Fin.cons e C.W) P‖ = 1 :=
    fun h => hnot fun P h1 h2 => by
      rw [restrictValuation_apply, coe_mvPolynomial_aeval, hcoe]
      exact normValuation_eq_one_iff.2 (h P
        (fun d => normValuation_le_one_iff.1 (h1 d : ValuationAtlases.normValuation Ω (algebraMap k Ω (P.coeff d)) ≤ 1))
        (h2.imp fun d hd => normValuation_eq_one_iff.1 (hd : ValuationAtlases.normValuation Ω (algebraMap k Ω (P.coeff d)) = 1)))
  push Not at hnot'
  obtain ⟨P, hP1, ⟨d₀, hd₀⟩, hPne⟩ := hnot'
  set H := MvPolynomial.finSuccEquiv k C.s P with hH
  have hcc : ∀ l m, (H.coeff l).coeff m = P.coeff (m.cons l) := fun l m =>
    MvPolynomial.finSuccEquiv_coeff_coeff m P l
  have hc1 : ∀ l m, ‖algebraMap k Ω ((H.coeff l).coeff m)‖ ≤ 1 := fun l m => by rw [hcc]; exact hP1 _
  set hl : ℕ → Ω := fun l => MvPolynomial.aeval C.W (H.coeff l) with hhl
  have hlA : ∀ l, hl l ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (ValuationAtlases.normValuation Ω)) (Set.range C.W) := fun l =>
    aeval_mem_adjoin_range_of_norm_coeff_le_one C.W _ (hc1 l)
  have hl1 : ∀ l, ‖hl l‖ ≤ 1 := fun l =>
    norm_le_one_of_mem_ring C (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact C.W_mem i) (hlA l))
  set N := H.natDegree with hN
  have htot : MvPolynomial.aeval (Fin.cons e C.W) P = ∑ l ∈ Finset.range (N + 1), hl l * e ^ l := by
    rw [aeval_cons_eq_eval_map_finSuccEquiv, eval_eq_sum_range' (n := N + 1) (Nat.lt_succ_of_le natDegree_map_le)]
    simp only [coeff_map]
    rfl
  have hU : ∀ l, (∃ m, ‖algebraMap k Ω ((H.coeff l).coeff m)‖ = 1) → ‖hl l‖ = 1 := fun l h =>
    normValuation_eq_one_iff.1 (C.resIndep _ (fun m => normValuation_le_one_iff.2 (hc1 l m)) (h.imp fun m hm => normValuation_eq_one_iff.2 hm))
  have hnU : ∀ l, (¬ ∃ m, ‖algebraMap k Ω ((H.coeff l).coeff m)‖ = 1) → ‖hl l‖ < 1 := fun l h =>
    norm_aeval_lt_one_of_norm_coeff_lt_one hW1 _ fun m => lt_of_le_of_ne (hc1 l m) fun e => h ⟨m, e⟩
  set S := (Finset.range (N + 1)).filter fun l => ∃ m, ‖algebraMap k Ω ((H.coeff l).coeff m)‖ = 1 with hSdef
  have hS : d₀ 0 ∈ S := by
    refine Finset.mem_filter.2 ⟨?_, d₀.tail, by rw [hcc, Finsupp.cons_tail]; exact hd₀⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_natDegree_of_ne_zero fun h0 => ?_
    have := hcc (d₀ 0) d₀.tail
    rw [h0, MvPolynomial.coeff_zero_apply, Finsupp.cons_tail] at this
    rw [← this, map_zero, norm_zero] at hd₀
    exact zero_ne_one hd₀
  obtain ⟨d, hdS, hdmax⟩ : ∃ d ∈ S, ∀ l ∈ S, l ≤ d := ⟨S.max' ⟨_, hS⟩, S.max'_mem _, fun l hl => S.le_max' l hl⟩
  have hdN : d ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hdS).1)
  have hd1 : ‖hl d‖ = 1 := hU d (Finset.mem_filter.1 hdS).2
  have hlt : ‖MvPolynomial.aeval (Fin.cons e C.W) P‖ < 1 := lt_of_le_of_ne (by
    rw [htot]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => by
      rw [norm_mul, norm_pow, he, one_pow, mul_one]; exact hl1 l) hPne
  have hsplit := Finset.sum_range_add_sum_Ico (fun l => hl l * e ^ l) (Nat.succ_le_succ hdN)
  have hhi : ‖∑ l ∈ Finset.Ico (d + 1) (N + 1), hl l * e ^ l‖ < 1 :=
    norm_sum_lt_of_forall_norm_lt _ _ zero_lt_one fun l hl' => by
      rw [norm_mul, norm_pow, he, one_pow, mul_one]
      refine hnU l fun hm => ?_
      have h1 := hdmax l (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_Ico.1 hl').2, hm⟩)
      have h2 := (Finset.mem_Ico.1 hl').1
      omega
  have hlow : ‖∑ l ∈ Finset.range (d + 1), hl l * e ^ l‖ < 1 := by
    have e1 : ∑ l ∈ Finset.range (d + 1), hl l * e ^ l =
        MvPolynomial.aeval (Fin.cons e C.W) P - ∑ l ∈ Finset.Ico (d + 1) (N + 1), hl l * e ^ l := by
      rw [htot, ← hsplit, add_sub_cancel_right]
    rw [e1]
    have := norm_sub_le_max_norm_sub (MvPolynomial.aeval (Fin.cons e C.W) P) 0
      (∑ l ∈ Finset.Ico (d + 1) (N + 1), hl l * e ^ l)
    rw [sub_zero, zero_sub, norm_neg] at this
    exact this.trans_lt (max_lt hlt hhi)
  refine ⟨d, hl, ?_, hlA, hd1, hlow⟩
  by_contra hd0
  have hd00 : d = 0 := by omega
  subst hd00
  rw [zero_add, Finset.sum_range_one, pow_zero, mul_one] at hlow
  exact absurd hd1 (ne_of_lt hlow)

end
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint
