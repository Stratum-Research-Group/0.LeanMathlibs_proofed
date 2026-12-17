import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PsiMapIntegrality
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : GlobalFrame p j P)

lemma isIntegral_pow_prime {f : series j P} (hf : IsBounded f) (h : f ^ p ∈ smallElements j P) : supNorm f < 1 := by
  have h1 := h.2
  rw [supNorm_pow hf] at h1
  by_contra hc
  push_neg at hc
  exact absurd h1 (not_lt.2 (one_le_pow₀ hc))

lemma derivation_pow_prime {t : Fin j → series j P} (h : IsValuedDerivation (smallElements j P) t (derivation t) p) (i : Fin j) (f : series j P) :
    derivation t i (f ^ p) = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have e : f ^ p = f ^ (q + 1) := by rw [hq]
  rw [e, h.apply_pow]
  have e2 : ((q + 1 : ℕ) : series j P) = 0 := by rw [← hq]; exact series_prime
  rw [e2, zero_mul, zero_mul]

theorem isBasis_of_generator (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (t : Fin j → G.O)
    (ht : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (t l : series j P)) (h1 : ‖constantCoeff (jacobian fun l => (t l : series j P)).det‖ = 1) :
    DimensionThree.IsPullback p (fun l => restrictScalars (G.ψ (t l))) := by
  classical
  have hx : DimensionThree.IsPullback p (fun m => restrictScalars (G.ψ (G.u m))) := isBasis_map G.opb
  refine isBasis_of_linearIndependent _ _ hx ?_
  intro c hc
  choose a b ha hb hab using fun I => norm_ratio_eq G hbig (c I)
  have hb0 : ∀ J, restrictScalars (G.ψ (b J)) ≠ 0 := fun J h => by
    rw [residue_eq_zero_iff (hb J).le, hb J] at h; exact lt_irrefl _ h
  set d := ∏ J, restrictScalars (G.ψ (b J)) with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun J _ => hb0 J
  set α : (Fin j → Fin p) → G.O := fun I => a I * ∏ J ∈ Finset.univ.erase I, b J with hα
  have hαn : ∀ I, ‖G.ψ (α I)‖ ≤ 1 := fun I => by
    simp only [hα, map_mul, _root_.map_prod, norm_mul, norm_prod, hb, Finset.prod_const_one, mul_one]
    exact ha I
  have hcd : ∀ I, c I * d = restrictScalars (G.ψ (α I)) := fun I => by
    simp only [hα, map_mul, _root_.map_prod]
    rw [residue_mul (ha I) (norm_prod_le_one _ _ fun J _ => (hb J).le),
      map_prod _ _ fun J _ => (hb J).le, hab I, hd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    field_simp [hb0 I]
  have htn : ∀ l, ‖G.ψ (t l)‖ ≤ 1 := fun l => isIntegral_norm_psi G (ht l)
  set Q : G.O := ∑ I, (∏ m, t m ^ (I m : ℕ)) * α I ^ p with hQ
  have hQ1 : ‖G.ψ Q‖ ≤ 1 := by
    rw [hQ, _root_.map_sum]
    refine norm_sum_le_one _ _ fun I _ => ?_
    rw [map_mul, _root_.map_pow, _root_.map_prod, norm_mul, norm_pow]
    refine mul_le_one₀ (norm_prod_le_one _ _ fun m _ => ?_) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (hαn I))
    rw [_root_.map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (htn m)
  have hQ0 : restrictScalars (G.ψ Q) = 0 := by
    have e : G.ψ Q = ∑ I, (∏ m, G.ψ (t m) ^ (I m : ℕ)) * G.ψ (α I) ^ p := by
      simp only [hQ, _root_.map_sum, map_mul, _root_.map_pow, _root_.map_prod]
    rw [e, map_sum_basis htn _ hαn]
    have : ∑ I, valuationMap (fun l => restrictScalars (G.ψ (t l))) I * (c I * d) ^ p = 0 := by
      simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul, hc, zero_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun I _ => by rw [hcd]; rfl
  have hQs : (Q : series j P) ∈ smallElements j P := by
    refine ⟨(G.O_eq _).1 Q.2, ?_⟩
    rw [← G.iso]; exact (residue_eq_zero_iff hQ1).1 hQ0
  have hind := linearIndependent (p := p) (derivation_conditions (p := p) ht h1) (j * p) Finset.univ
    (fun (I : Fin j → Fin p) l => (I l : ℕ)) (fun I => ((α I : G.O) : series j P) ^ p)
    (fun I _ J _ h => funext fun l => Fin.ext (congrFun h l)) (fun I _ l => (I l).2)
    (fun I _ => by
      calc ∑ l, ((I l : ℕ)) ≤ ∑ _l : Fin j, p := Finset.sum_le_sum fun l _ => (I l).2.le
        _ = j * p := by simp)
    (fun i I _ => by
      rw [derivation_pow_prime (derivation_conditions (p := p) ht h1)]
      exact (smallElements j P).zero_mem)
    (by
      have e : ∑ I, monomialFactor (fun l => (t l : series j P)) (fun l => (I l : ℕ)) * ((α I : G.O) : series j P) ^ p =
          (Q : series j P) := by
        simp only [hQ, monomialFactor]; push_cast; rfl
      rw [e]; exact hQs)
  funext I
  have hsI := isIntegral_pow_prime ((G.O_eq _).1 (α I).2) (hind I (Finset.mem_univ I))
  have hr : restrictScalars (G.ψ (α I)) = 0 := (residue_eq_zero_iff (hαn I)).2 (by rw [G.iso]; exact hsI)
  have := hcd I
  rw [hr] at this
  exact (mul_eq_zero.1 this).resolve_right hd0

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
