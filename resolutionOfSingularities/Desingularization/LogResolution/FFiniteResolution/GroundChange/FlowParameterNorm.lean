import Desingularization.LogResolution.FFiniteResolution.GroundChange.LeafAnchor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowCoefficient
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PosCoeffNormBound
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def NormFlowParamLtOne : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y, (∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj) → ‖((W.lam : Y.T.K') : P)‖ < 1

theorem flowMovesApproxHomBounded_of_normFlowParamLtOne [CharP k p] (hF0 : NormFlowParamLtOne k p) (hG1 : FlowMovingBasisUniformlyBounded k p) (hLay : LastCoordMemExactBasis k p) :
    FlowMovesApproxHomBounded k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hs he hkap F Δ hO hW W
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hs0 : ∀ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj ∨ (Y.T.an.s0 i : K) ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t j := by
    intro i
    obtain ⟨i', hi'⟩ := Y.T.s0_mem i
    rw [hi', Y.tb_eq i']
    by_cases hl : ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) = j
    · left
      have : Fin.cast Y.l_eq i' = Fin.last j := Fin.ext hl
      rw [this]
      rfl
    · right
      have h2 := (Fin.cast Y.l_eq i').2
      exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj (Fin.cast Y.l_eq i'), by
        show ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) < j; omega, rfl⟩
  have hgen0 : ∀ i (ρ : ℝ), 0 ≤ ρ → ((Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj → ‖W.lam‖ ≤ ρ) →
      PositiveCoeffNormBound.PosCoeffNormLE W.ψ Y.T.an.al ρ (Y.T.an.s0 i) := by
    intro i ρ hρ hl m hm
    rcases hs0 i with h | h
    · rw [W.mv _ (by rw [Y.T.an.al_s0 i]; exact congrArg η h)]
      rw [map_add, coeff_C, if_neg (by omega), zero_add, ← pow_one (X : PowerSeries Y.T.K'),
        coeff_C_mul_X_pow]
      split_ifs
      · exact hl h
      · rw [norm_zero]; exact hρ
    · rw [W.apply_eq_C_of_base _ _ h (Y.T.an.al_s0 i), coeff_C, if_neg (by omega), norm_zero]
      exact hρ
  have hal : ∀ c, ‖Y.T.an.al c‖ ≤ 1 := fun c => Y.T.an.al_le c
  by_cases hB : ∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj
  · have hlam := hF0 K P v G η n t s e' j hj hη hF hsj Y hs he hkap W hB
    have hg1 := hG1 K P v G η n t s e' j hj hη hF hsj Y hs he hkap F Δ hO hW W hB
    choose r hr1 hr using hg1
    obtain ⟨R, hR1, hRr⟩ : ∃ R : ℝ, R < 1 ∧ ∀ b, r b ≤ R := by
      rcases isEmpty_or_nonempty (Fin Y.T.an.e'') with he | he
      · exact ⟨0, zero_lt_one, fun b => he.elim b⟩
      · exact ⟨Finset.univ.sup' Finset.univ_nonempty r,
          (Finset.sup'_lt_iff _).2 fun b _ => hr1 b, fun b => Finset.le_sup' r (Finset.mem_univ b)⟩
    refine ⟨max ‖W.lam‖ R, max_lt hlam hR1, fun c m hm => ?_⟩
    refine PositiveCoeffNormBound.posCoeffNormLE_of_isPBasis Y.T.an.pbst W.le hal (le_max_of_le_left (norm_nonneg _))
      (max_le hlam.le hR1.le) ?_ c m hm
    rintro (i | b)
    · exact hgen0 i _ (le_max_of_le_left (norm_nonneg _)) fun _ => le_max_left _ _
    · exact fun m hm => (hr b m hm).trans ((hRr b).trans (le_max_right _ _))
  · have he0 : Y.T.an.e'' = 0 := by
      have h1 : ¬ (Y.sF ≤ j ∧ j < Y.sF + Y.eF) := fun h =>
        hB (hLay K P v G η n t s e' j hj hη hF hsj Y hs he hkap h.1 h.2)
      rw [Y.e''_eq]
      omega
    refine ⟨0, zero_lt_one, fun c m hm => ?_⟩
    refine PositiveCoeffNormBound.posCoeffNormLE_of_isPBasis Y.T.an.pbst W.le hal le_rfl zero_le_one ?_ c m hm
    rintro (i | b)
    · exact hgen0 i 0 le_rfl fun h => absurd ⟨i, h⟩ hB
    · exact absurd b.2 (by omega)

namespace ContractingPolydiscCoeff

theorem norm_sum_lt {F : Type*} [NormedField F] [IsUltrametricDist F] {ι : Type*} (s : Finset ι) (f : ι → F)
    {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]

theorem norm_coeff_lt_of_isContractingPolydisc {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {v : Valuation K ℝ≥0} {η : K →ₐ[k] P} (hη : ∀ g, ‖η g‖ = v g) {n s : ℕ} {t : Fin n → K}
    (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) {B : IntermediateField k K} (hB : ∀ m : Fin n, (m : ℕ) < s → t m ∈ B)
    {σ : Type} {Ψ : K →ₐ[k] MvPowerSeries σ P} (hΨ : Desingularization.LogResolution.FiberSystems.IsContractingPolydisc B η Ψ) :
    ∀ (N : ℕ) (g : K), g ≠ 0 → ∀ I : σ →₀ ℕ, (∃ m, ¬ p ^ N ∣ I m) → ‖MvPowerSeries.coeff I (Ψ g)‖ < ‖η g‖ := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hpos : ∀ g : K, g ≠ 0 → 0 < ‖η g‖ := fun g hg => by
    rw [hη]; exact_mod_cast (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hg))
  intro N
  induction N with
  | zero => intro g _ I ⟨m, hm⟩; exact absurd (by rw [pow_zero]; exact one_dvd _) hm
  | succ N ih =>
    intro g hg I ⟨m0, hm0⟩
    obtain ⟨a, ha⟩ := hgr.2.2 g hg
    set S := ∑ J, (∏ m, t m.1 ^ (J m : ℕ)) * a J ^ p with hS
    have hlt : ‖η (g - S)‖ < ‖η g‖ := by rw [hη, hη]; exact_mod_cast ha
    have hSg : ‖η S‖ = ‖η g‖ := by
      have h1 : η S = η g - η (g - S) := by rw [map_sub]; ring
      rw [h1, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hlt.ne'),
        norm_neg, max_eq_left hlt.le]
    have hdecomp : Ψ g = ∑ J, MvPowerSeries.C (η (∏ m, t m.1 ^ (J m : ℕ))) * Ψ (a J) ^ p + Ψ (g - S) := by
      have : g = S + (g - S) := by ring
      conv_lhs => rw [this]
      rw [map_add, hS, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_mul, map_pow, hΨ.cst _ (Subalgebra.prod_mem _ fun m _ => Subalgebra.pow_mem _ (hB m.1 m.2) _)]
    rw [hdecomp, map_add, map_sum]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ((hΨ.contr _ I).trans_lt hlt))
    refine norm_sum_lt _ _ (hpos g hg) fun J _ => ?_
    rw [MvPowerSeries.coeff_C_mul, norm_mul]
    by_cases haJ : a J = 0
    · rw [haJ, map_zero, zero_pow hp0, map_zero, norm_zero, mul_zero]; exact hpos g hg
    have hterm : ‖η ((∏ m, t m.1 ^ (J m : ℕ)) * a J ^ p)‖ ≤ ‖η g‖ := by
      rw [← hSg, hη, hη]; exact_mod_cast hgr.1 a J
    rw [map_mul, map_pow, norm_mul, norm_pow] at hterm
    have hc : ‖MvPowerSeries.coeff I (Ψ (a J) ^ p)‖ < ‖η (a J)‖ ^ p := by
      rw [← MvPowerSeries.map_frobenius_expand p hp0, MvPowerSeries.coeff_map]
      by_cases hd : ∀ m, p ∣ I m
      · let I' : σ →₀ ℕ := Finsupp.mapRange (fun x => x / p) (Nat.zero_div p) I
        have hI : I = p • I' := by
          ext m
          simp only [I', Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
          exact (Nat.mul_div_cancel' (hd m)).symm
        rw [hI, MvPowerSeries.coeff_expand_smul, frobenius_def, norm_pow]
        have hI' : ¬ p ^ N ∣ I' m0 := by
          intro h
          apply hm0
          rw [hI, Finsupp.smul_apply, smul_eq_mul, pow_succ']
          exact Nat.mul_dvd_mul_left p h
        exact pow_lt_pow_left₀ (ih (a J) haJ I' ⟨m0, hI'⟩) (norm_nonneg _) hp0
      · simp only [not_forall] at hd
        obtain ⟨m, hm⟩ := hd
        rw [MvPowerSeries.coeff_expand_of_not_dvd p hp0 _ hm, map_zero, norm_zero]
        exact pow_pos (hpos _ haJ) p
    rcases eq_or_lt_of_le (norm_nonneg (η (∏ m, t m.1 ^ (J m : ℕ)))) with h0 | h0
    · rw [← h0, zero_mul]; exact hpos g hg
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hc h0) hterm

end ContractingPolydiscCoeff

theorem normFlowParamLtOne_of_existsGoodFiberSystem [CharP k p] (hLF : Desingularization.LogResolution.ArtinSchreierFlows.ExistsGoodFiberSystem k p) : NormFlowParamLtOne k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hs he hkap W ⟨i, hi⟩
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨y, Ψ, -, hFib, I, hI⟩ := hLF K P v G η n t s e' j hj hη hF hsj Y hs he hkap W
  set x := Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj with hx
  have hl0 : ((W.lam : Y.T.K') : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hI0 : I ≠ 0 := by
    rintro rfl
    simp [Desingularization.LogResolution.ArtinSchreierFlows.normalizedDisplacement] at hI
  have hcoef : ‖MvPowerSeries.coeff I (Ψ x)‖ = ‖((W.lam : Y.T.K') : P)‖ := by
    rw [Desingularization.LogResolution.ArtinSchreierFlows.normalizedDisplacement, MvPowerSeries.coeff_smul, map_sub, MvPowerSeries.coeff_C, if_neg hI0, sub_zero,
      norm_mul, norm_inv] at hI
    have h0 : 0 < ‖((W.lam : Y.T.K') : P)‖ := norm_pos_iff.2 hl0
    field_simp at hI
    linarith
  have hB : ∀ m : Fin n, (m : ℕ) < s → t m ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t j := fun m hm =>
    IntermediateField.subset_adjoin k _ ⟨m, by show (m : ℕ) < j; omega, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, norm_zero] at hcoef
    exact hl0 (norm_eq_zero.1 hcoef.symm)
  obtain ⟨m0, hm0⟩ : ∃ m0, I m0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hI0 (Finsupp.ext h)
  set N := ∑ m, I m
  have hN : ¬ p ^ N ∣ I m0 := by
    intro hd
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
    have h2 : I m0 ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m0)
    have h3 := Nat.lt_pow_self (n := N) (Fact.out : p.Prime).one_lt
    omega
  have hsm := ContractingPolydiscCoeff.norm_coeff_lt_of_isContractingPolydisc hη hF.gr hB hFib.ctr N x hx0 I ⟨m0, hN⟩
  have hηx : ‖η x‖ = 1 := by
    have := Y.T.an.triv _ (Y.T.an.s0 i).2 (by rw [hi]; exact hx0)
    rw [hi] at this
    exact this
  rw [hcoef, hηx] at hsm
  exact hsm

theorem flowMovesApproxHomBounded_of_existsGoodFiberSystem [CharP k p] (hLF : Desingularization.LogResolution.ArtinSchreierFlows.ExistsGoodFiberSystem k p) (hG1 : FlowMovingBasisUniformlyBounded k p) : FlowMovesApproxHomBounded k p :=
  flowMovesApproxHomBounded_of_normFlowParamLtOne k p (normFlowParamLtOne_of_existsGoodFiberSystem k p hLF) hG1 (movingCoord_mem_anchorBasis k p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
