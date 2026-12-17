import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.FrobeniusApproximation
import Desingularization.SemistableReduction.AbhyankarInequality.SeparableHenselizationTheorems
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlmostOrthogonalPBasis
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ImmediateRadicialCorank
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassDivision
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.ImmediateExtensions.RootDiscs

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem pthRootInfDistLe_of_henselization (hHBasic : HenselizationIsImmediateIdempotent k Ω w) (hHIso : HenselizationIsConjugateIsometric k Ω w) :
    LocalMonomialization.PthRootInfDistLe k Ω w p := by
  classical
  intro E z τ hzp hz hτ hdeg
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hp : p.Prime := Fact.out
  obtain ⟨E', hE'⟩ := (hHBasic E).1
  have hsub : (E : Set Ω) ⊆ Desingularization.henselization w E := (hHBasic E).2.1
  obtain ⟨-, -, hdist⟩ := (hHBasic E).2.2.2 E' hE'
  have hG : IsConjugateIsometric w E' := hHIso E E' hE'
  have hEE' : ∀ x ∈ E, x ∈ E' := fun x hx => by
    rw [← SetLike.mem_coe, hE']; exact hsub hx
  have hP0 : (minpoly E τ).map (algebraMap E Ω) ≠ 0 := ((minpoly.monic hτ).map _).ne_zero
  obtain ⟨hint, hdeg'⟩ := isIntegral_and_natDegree_minpoly_le E' _ hP0
    (fun i => by rw [coeff_map]; exact hEE' _ (SetLike.coe_mem _)) τ
    (by rw [eval_map_algebraMap]; exact minpoly.aeval E τ)
  rw [natDegree_map] at hdeg'
  set f := minpoly E' τ with hfdef
  set m := f.natDegree
  have hm0 : 0 < m := minpoly.natDegree_pos hint
  have hmp : m < p := lt_of_le_of_lt hdeg' hdeg
  have hmk : (m : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro hd; exact absurd (Nat.le_of_dvd hm0 hd) (not_le.mpr hmp)
  have hmw : w (m : Ω) = 1 := by
    have h1 : (m : Ω) ^ p = m := by
      have := map_natCast (frobenius Ω p) m
      rwa [frobenius_def] at this
    have h0 : (m : Ω) ≠ 0 := by
      rw [← map_natCast (algebraMap k Ω)]; exact (_root_.map_ne_zero _).2 hmk
    have h2 : w (m : Ω) ^ p = w (m : Ω) := by rw [← map_pow, h1]
    have h3 : w (m : Ω) ≠ 0 := by simpa using h0
    have h4 : w (m : Ω) ^ (p - 1) = 1 := by
      have : w (m : Ω) ^ (p - 1) * w (m : Ω) = 1 * w (m : Ω) := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le, h2, one_mul]
      exact mul_right_cancel₀ h3 this
    exact (pow_eq_one_iff_of_nonneg zero_le (by have := hp.two_le; omega)).1 h4
  have hm0Ω : (m : Ω) ≠ 0 := by intro h0; rw [h0, map_zero] at hmw; exact zero_ne_one hmw
  set P := f.map (algebraMap E' Ω)
  have hPm : P.Monic := (minpoly.monic hint).map _
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : Multiset.card P.roots = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hsum : P.roots.sum ∈ E' := by
    have h1 := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hPm
    rw [nextCoeff_map (algebraMap E' Ω).injective] at h1
    have e : P.roots.sum = -(algebraMap E' Ω f.nextCoeff) := by rw [h1, neg_neg]
    rw [e]; exact neg_mem (SetLike.coe_mem _)
  have hzpE' : z ^ p ∈ E' := hEE' _ hzp
  have hconj : ∀ x ∈ P.roots, w (z - x) = w (z - τ) := by
    intro x hx
    have hx' : aeval x f = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hPm.ne_zero).mp hx
    have huint : IsIntegral E' (z ^ p - τ ^ p) :=
      (isIntegral_algebraMap (x := (⟨z ^ p, hzpE'⟩ : E'))).sub (hint.pow p)
    have h1 : aeval τ ((minpoly E' (z ^ p - τ ^ p)).comp (C (⟨z ^ p, hzpE'⟩ : E') - X ^ p)) = 0 := by
      simp [aeval_comp]
    have h2 := aeval_eq_zero_of_minpoly_root E' τ x hint hx' _ h1
    have h3 : aeval (z ^ p - x ^ p) (minpoly E' (z ^ p - τ ^ p)) = 0 := by
      simpa [aeval_comp] using h2
    have h4 := hG _ _ huint h3
    have e1 : z ^ p - x ^ p = (z - x) ^ p := by rw [sub_pow_char]
    have e2 : z ^ p - τ ^ p = (z - τ) ^ p := by rw [sub_pow_char]
    rw [e1, e2, map_pow, map_pow] at h4
    rcases lt_trichotomy (w (z - x)) (w (z - τ)) with hl | he | hg
    · exact absurd h4 (pow_lt_pow_left₀ hl zero_le hp.ne_zero).ne
    · exact he
    · exact absurd h4 (pow_lt_pow_left₀ hg zero_le hp.ne_zero).ne'
  set c := P.roots.sum / (m : Ω)
  have hcE' : c ∈ E' := E'.div_mem hsum (_root_.natCast_mem E' m)
  have hzc : w (z - c) ≤ w (z - τ) := by
    have e : z - c = (P.roots.map fun x => z - x).sum / (m : Ω) := by
      rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard,
        Multiset.map_id', nsmul_eq_mul]
      simp only [c]; field_simp
    rw [e, map_div₀, hmw, div_one]
    apply valuation_sum_le
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact (hconj x hx).le
  have hdle : LocalMonomialization.infDist w z E ≤ w (z - c) := by rw [← hdist z]; exact infDist_le w E' z c hcE'
  have hInfDistLe : LocalMonomialization.infDist w z E ≤ w (z - τ) := hdle.trans hzc
  refine ⟨hInfDistLe, fun hna => lt_of_le_of_ne hInfDistLe fun heq => ?_⟩
  rcases eq_zero_or_pos (LocalMonomialization.infDist w z E) with h0 | hpos
  · have hzτ : z = τ := sub_eq_zero.mp ((Valuation.zero_iff w).mp (h0 ▸ heq).symm)
    have hirr : Irreducible (X ^ p - C (⟨z ^ p, hzp⟩ : E)) := by
      refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
      have h5 : (b : Ω) ^ p = z ^ p := by simpa using congrArg Subtype.val hb
      have h6 : ((b : Ω) - z) ^ p = 0 := by rw [sub_pow_char, h5, sub_self]
      have h7 : (b : Ω) = z := sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp h6)
      exact h7 ▸ b.2
    have hmin : X ^ p - C (⟨z ^ p, hzp⟩ : E) = minpoly E z :=
      minpoly.eq_of_irreducible_of_monic hirr (by simp) (monic_X_pow_sub_C _ hp.ne_zero)
    have hdz : (minpoly E z).natDegree = p := by rw [← hmin, natDegree_X_pow_sub_C]
    rw [hzτ] at hdz
    omega
  · have hch : c ∈ Desingularization.henselization w E := by rw [← hE']; exact hcE'
    obtain ⟨c₁, hc₁, hcc⟩ := hch.2 _ hpos
    have hzc_eq : w (z - c) = LocalMonomialization.infDist w z E := le_antisymm (hzc.trans heq.ge) hdle
    apply hna c₁ hc₁
    have e : z - c₁ = (z - c) + (c - c₁) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hzc_eq]; exact hcc), hzc_eq]

end Desingularization.SemistableReduction.ImmediateExtensions

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem forAllAlgClosedValued_pthRootInfDistLe : ForAllAlgClosedValued k fun Ω _ _ w => LocalMonomialization.PthRootInfDistLe k Ω w p := fun Ω _ _ _ w =>
  ImmediateExtensions.pthRootInfDistLe_of_henselization (ImmediateExtensions.HenselizationClosureDistance.henselizationIsImmediateIdempotent w) fun F E hE =>
    ImmediateExtensions.HenselizationCompletion.isConjugateIsometric_of_henselization_eq w E p (((ImmediateExtensions.HenselizationClosureDistance.henselizationIsImmediateIdempotent w) F).2.2.2 E hE).2.1

theorem existsAlmostOrthogonalPBasis : ExistsAlmostOrthogonalPBasis k p := existsAlmostOrthogonalPBasis_of_pthRootInfDistLe existsIsometricEmbeddingAlgClosed (forAllAlgClosedValued_pthRootInfDistLe p)
theorem existsTaylorMapWithHasseBound : ExistsTaylorMapWithHasseBound k p := Desingularization.SemistableReduction.AlgClosedValuedFields.existsTaylorMapWithHasseBound
include p in
theorem existsWeierstrassDivisor : ExistsWeierstrassDivisor k := Desingularization.SemistableReduction.AlgClosedValuedFields.existsWeierstrassDivisor (p := p)

theorem forAllAlgClosedValued_existsFinsetDeterminingRanks : ForAllAlgClosedValued k fun Ω _ _ w => ExistsFinsetDeterminingRanks k Ω w := fun Ω _ _ _ w L hL =>
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω w := hL.2.1
  existsFinsetDeterminingRanks_of_abhyankarInequality hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) L hL

end Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields
