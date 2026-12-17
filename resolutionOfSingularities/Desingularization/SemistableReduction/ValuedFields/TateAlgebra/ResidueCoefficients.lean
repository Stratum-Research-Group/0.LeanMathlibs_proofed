import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralSubringReduction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteredEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma exists_trunc_approx {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : MvPolynomial σ (stalk E), ∀ I, ‖coeff I (f - ((MvPolynomial.map (stalk E).subtype g :
      MvPolynomial σ E) : MvPowerSeries σ E))‖ < δ := by
  classical
  set S := ((mem_integralSubring.1 hf).2 δ hδ).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I ⟨coeff I f, mem_integers.2 ((mem_integralSubring.1 hf).1 I)⟩, fun I => ?_⟩
  rw [_root_.map_sub, MvPolynomial.coeff_coe, _root_.map_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]
  by_cases hI : I ∈ S
  · rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => absurd hI h), if_pos rfl]
    simpa using hδ
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by intro h; subst h; exact hI hb)), sub_zero]
    have : ¬ δ ≤ ‖coeff I f‖ := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact not_le.1 this

end

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

lemma residueCoeff_eval_polynomial (g : MvPolynomial (Fin m) (stalk E)) (z : Fin m → stalk E) :
    residueClass (MvPolynomial.eval (fun l => (z l : E)) (MvPolynomial.map (stalk E).subtype g)) =
      MvPolynomial.eval (fun l => IsLocalRing.residue (stalk E) (z l))
        (MvPolynomial.map (IsLocalRing.residue (stalk E)) g) := by
  have h1 : MvPolynomial.eval (fun l => (z l : E)) (MvPolynomial.map (stalk E).subtype g) =
      (stalk E).subtype (MvPolynomial.eval z g) := by
    rw [MvPolynomial.eval_map]
    show _ = (stalk E).subtype (MvPolynomial.eval₂ (RingHom.id _) z g)
    rw [MvPolynomial.hom_eval₂]; rfl
  have h2 : MvPolynomial.eval (fun l => IsLocalRing.residue (stalk E) (z l))
      (MvPolynomial.map (IsLocalRing.residue (stalk E)) g) =
      IsLocalRing.residue (stalk E) (MvPolynomial.eval z g) := by
    rw [MvPolynomial.eval_map]
    show _ = IsLocalRing.residue (stalk E) (MvPolynomial.eval₂ (RingHom.id _) z g)
    rw [MvPolynomial.hom_eval₂]; rfl
  rw [h1, h2]; exact residueCoeff_def _

theorem residueCoeff_eval {f : MvPowerSeries (Fin m) E} (hf : f ∈ integerRing (Fin m) E) {z : Fin m → E}
    (hz : ∀ l, ‖z l‖ ≤ 1) :
    ‖evalAt z f‖ ≤ 1 ∧ residueClass (evalAt z f) = MvPolynomial.eval (fun l => residueClass (z l)) (reduction f) := by
  have hle : ‖evalAt z f‖ ≤ 1 :=
    (norm_eval_le hz f (isBounded_of_isRestricted (mem_integralSubring.1 hf).2)).trans (gaussNorm_le_one_of_mem hf)
  refine ⟨hle, ?_⟩
  obtain ⟨g, hg⟩ := exists_trunc_approx hf (by norm_num : (0 : ℝ) < 1 / 2)
  set G : MvPowerSeries (Fin m) E := ((MvPolynomial.map (stalk E).subtype g : MvPolynomial (Fin m) E) :
    MvPowerSeries (Fin m) E)
  have hG : G ∈ integerRing (Fin m) E := coe_mem_integralSubring (isIntegralPolynomial_map g)
  have hd : f - G ∈ integerRing (Fin m) E := (integerRing (Fin m) E).sub_mem hf hG
  have hsd : supNorm (f - G) < 1 :=
    lt_of_le_of_lt (supNorm_le (by norm_num) fun I => (hg I).le) (by norm_num)
  have hrd : reduction f = MvPolynomial.map (IsLocalRing.residue (stalk E)) g := by
    rw [reduction_congr hf hG hsd]; exact reduction_coe_map g
  have hev : evalAt z f = evalAt z G + evalAt z (f - G) := by
    rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub hz (mem_integralSubring.1 hf).2 (mem_integralSubring.1 hG).2]; ring
  have hsmall : ‖evalAt z (f - G)‖ < 1 :=
    (norm_eval_le hz _ (isBounded_of_isRestricted (mem_integralSubring.1 hd).2)).trans_lt hsd
  have hGv : evalAt z G = MvPolynomial.eval z (MvPolynomial.map (stalk E).subtype g) := by
    rw [evalAt_coe]; rfl
  have hGle : ‖evalAt z G‖ ≤ 1 :=
    (norm_eval_le hz G (isBounded_of_isRestricted (mem_integralSubring.1 hG).2)).trans (gaussNorm_le_one_of_mem hG)
  rw [residueCoeff_congr hle hGle (by rw [hev]; simpa using hsmall), hGv, hrd]
  have := residueCoeff_eval_polynomial g (fun l => ⟨z l, mem_integers.2 (hz l)⟩)
  simp only at this
  rw [this]
  congr 2
  funext l
  exact (residueCoeff_def _).symm

end

section
variable {m : ℕ} {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] (i : E →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)

def generators (z : Fin m → F) : Prop :=
  (∀ l, ‖z l‖ ≤ 1) ∧ ∀ G : MvPolynomial (Fin m) (residue E), G ≠ 0 →
    MvPolynomial.eval (fun l => residueClass (z l)) (MvPolynomial.map (residueMap i hi) G) ≠ 0

lemma exists_coeff_norm_eq_max {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (h0 : f ≠ 0) :
    ∃ I₀, coeff I₀ f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖coeff I₀ f‖ := by
  classical
  obtain ⟨I₁, hI₁⟩ : ∃ I, coeff I f ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (MvPowerSeries.ext fun I => by simp [h I])
  have hpos : 0 < ‖coeff I₁ f‖ := norm_pos_iff.2 hI₁
  set S := (hf _ hpos).toFinset
  have hS : S.Nonempty := ⟨I₁, (Set.Finite.mem_toFinset _).2 (Set.mem_setOf.2 le_rfl)⟩
  obtain ⟨I₀, hI₀S, hmax⟩ := S.exists_max_image (fun I => ‖coeff I f‖) hS
  have h₀ : ‖coeff I₁ f‖ ≤ ‖coeff I₀ f‖ := Set.mem_setOf.1 ((Set.Finite.mem_toFinset (hf _ hpos)).1 hI₀S)
  refine ⟨I₀, norm_pos_iff.1 (hpos.trans_le h₀), fun I => ?_⟩
  by_cases hI : I ∈ S
  · exact hmax I hI
  · have : ¬ ‖coeff I₁ f‖ ≤ ‖coeff I f‖ := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact (not_le.1 this).le.trans h₀

include hi in
theorem norm_eval_generator {f : MvPowerSeries (Fin m) E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) {z : Fin m → F}
    (hz : generators i hi z) : ‖evalAt z (map i f)‖ = supNorm f := by
  by_cases h0 : f = 0
  · subst h0; rw [_root_.map_zero, eval_zero, norm_zero, supNorm_zero]
  obtain ⟨I₀, hI₀, hmax⟩ := exists_coeff_norm_eq_max hf h0
  set c := coeff I₀ f
  have hsup : supNorm f = ‖c‖ :=
    le_antisymm (supNorm_le (norm_nonneg _) hmax) (norm_coeff_le_supNorm (isBounded_of_isRestricted hf) I₀)
  set f' := c⁻¹ • f
  have hf' : f' ∈ integerRing (Fin m) E := by
    refine ⟨fun I => ?_, isRestricted_smul _ hf⟩
    rw [coeff_smul, norm_mul, norm_inv]
    rw [inv_mul_le_one₀ (norm_pos_iff.2 hI₀)]; exact hmax I
  have hrd : reduction f' ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff I₀) h
    rw [coeff_reduction hf'.2, MvPolynomial.coeff_zero_apply, coeff_smul, inv_mul_cancel₀ hI₀] at this
    exact residueCoeff_ne_zero (norm_one) this
  have hQ : map i f' ∈ integerRing (Fin m) F := map_mem_integralSubring i hi hf'
  obtain ⟨hle, hrc⟩ := residueCoeff_eval hQ hz.1
  rw [reduction_map i hi hf'.2] at hrc
  have hne : residueClass (evalAt z (map i f')) ≠ 0 := by rw [hrc]; exact hz.2 _ hrd
  have h1 : ‖evalAt z (map i f')‖ = 1 := gaussNorm_eq_one_of_residueCoeff_ne_zero hne
  have h2 : evalAt z (map i f') = i c⁻¹ * evalAt z (map i f) := by
    have : map i f' = i c⁻¹ • map i f := by
      ext I; simp [f', coeff_map]
    rw [this, eval_smul hz.1]
  rw [h2, norm_mul, hi, norm_inv] at h1
  rw [hsup]
  have hc : 0 < ‖c‖ := norm_pos_iff.2 hI₀
  field_simp at h1
  linarith

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
