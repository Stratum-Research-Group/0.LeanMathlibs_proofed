import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.PBasisExpansion
import Desingularization.SemistableReduction.InitialFrames.ApproximateRoots
import Desingularization.SemistableReduction.InitialFrames.SimpleRootApproximation
import Desingularization.SemistableReduction.InitialFrames.MonicApproximation
import Desingularization.SemistableReduction.InitialFrames.SubtowerCompletedField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames.PBasisCoefficients

theorem layersHaveHenselApproximation_of_perfect {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    LayersHaveHenselApproximation k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hFr hsj hBig hJ hSt E L Y
  have hn : ∀ x, ‖L.η x‖ = v x := fun x => (Y.iso x).trans (hv x)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : IsAlgClosed E.Q := E.big.ac
  refine ⟨?_, ?_⟩
  · intro h N hh
    obtain ⟨r, b, a, hb, hle, hlt⟩ := exists_sum_mul_pow_pow_valuation_sub_lt v hFr.gr (adjoinInitial k t j).toSubalgebra.toSubring
      (fun m => IntermediateField.subset_adjoin _ _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩) N h hh
    refine ⟨r, b, a, hb, fun i => ?_, ?_⟩
    · rw [hn, hn]; exact_mod_cast hle i
    · rw [hn, hn]; exact_mod_cast hlt
  · intro x hx g hg hx1 hgx hg'x
    have hK'j : L.K' ≤ L.Kj := by rw [L.Kj_eq]; exact le_sup_left
    have hy : x ^ p ^ S.a ∈ L.KKj := OrthonormalFamilies.pow_mem_subtowerCompletedField x hx
    have hy1 : ‖x ^ p ^ S.a‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
    have hone_g : ∃ i, ‖g.coeff i‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ i, ‖g.coeff i‖ < 1 := fun i => lt_of_le_of_ne (hg i).2 (hno i)
      have : ‖(Polynomial.derivative g).eval x‖ < 1 := by
        rw [Polynomial.eval_eq_sum_range]
        refine norm_sum_lt_of_forall_lt _ _ zero_lt_one fun i _ => ?_
        rw [Polynomial.coeff_derivative, norm_mul, norm_mul, norm_pow]
        have h1 : ‖((i : E.Q) + 1)‖ ≤ 1 := by
          have := IsUltrametricDist.norm_natCast_le_one E.Q (i + 1)
          push_cast at this; exact this
        calc ‖g.coeff (i + 1)‖ * ‖(i : E.Q) + 1‖ * ‖x‖ ^ i ≤ ‖g.coeff (i + 1)‖ * 1 * 1 := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hx1
          _ < 1 := by rw [mul_one, mul_one]; exact hlt _
      rw [hg'x] at this; exact lt_irrefl _ this
    set φ := iterateFrobenius E.Q p S.a
    have hφ : ∀ c, φ c = c ^ p ^ S.a := fun c => iterateFrobenius_def p S.a c
    have hGc : ∀ i, (g.map φ).coeff i ∈ L.Kj ∧ ‖(g.map φ).coeff i‖ ≤ 1 := fun i => by
      rw [Polynomial.coeff_map, hφ]
      exact ⟨L.Kj.pow_mem (hK'j (hg i).1) _, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg i).2⟩
    have hone : ∃ i, ‖(g.map φ).coeff i‖ = 1 := by
      obtain ⟨i, hi⟩ := hone_g
      exact ⟨i, by rw [Polynomial.coeff_map, hφ, norm_pow, hi, one_pow]⟩
    have hGy : ‖(g.map φ).eval (x ^ p ^ S.a)‖ < 1 := by
      rw [← hφ, Polynomial.eval_map, Polynomial.eval₂_at_apply, hφ, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hgx (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    obtain ⟨F, hFm, hFc, hFy⟩ := exists_monic_norm_eval_lt_one L.Kj (g.map φ) hGc hone _ hy1 hGy
    have hfull : ∀ r : ℝ, 0 < r → ∃ c ∈ L.Kj, ‖c‖ = r := fun r hr => by
      obtain ⟨a0, ha0⟩ := hBig.onto r hr.le
      exact ⟨E.i a0, hK'j (L.le₁ a0), by rw [E.iso, ha0]⟩
    obtain ⟨c₁, hc₁, hyc⟩ := exists_mem_norm_sub_lt_one_of_norm_eval_lt_one L.KKj L.ζ L.ζ_add L.ζ_mul L.ζ_C L.ζ_iso hfull L.ζ_dense
      F.natDegree F hFm rfl hFc _ hy hy1 hFy
    have hc₁1 : ‖c₁‖ ≤ 1 := by
      have : c₁ = x ^ p ^ S.a - (x ^ p ^ S.a - c₁) := by ring
      rw [this]; exact Desingularization.SemistableReduction.AffinoidFrames.PBasisCoefficients.norm_sub_le_of_le hy1 hyc.le
    obtain ⟨d, e, b, hb, hspan, horth⟩ := L.rad
    obtain ⟨c₀, hc₀, hc₀'⟩ := exists_pow_pow_norm_sub_lt_one_of_orthonormal_basis L.K' L.Kj b hb hspan horth c₁ hc₁ hc₁1
    refine exists_mem_norm_sub_lt_one_of_pow_approx_of_simple_root L.K' x hx1 g hg hgx hg'x (S.a + e) c₀ hc₀ ?_
    have : x ^ p ^ (S.a + e) - c₀ = (x ^ p ^ S.a - c₁) ^ p ^ e + (c₁ ^ p ^ e - c₀) := by
      rw [sub_pow_char_pow, pow_add, pow_mul]; ring
    rw [this]
    refine norm_add_lt_of_lt ?_ hc₀'
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hyc (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end Desingularization.SemistableReduction.AffinoidFrames
