import Desingularization.LogResolution.AdditivePolynomials.ResidueCharacteristic
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma supNorm_lt_one_of_pow_mem_normLtOneAddSubgroup {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : f ^ p ∈ normLtOneAddSubgroup j P) : Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  have h1 := h.2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hf] at h1
  by_contra hc
  push_neg at hc
  exact absurd h1 (not_lt.2 (one_le_pow₀ hc))

lemma dualDerivation_pow_char_eq_zero {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsDerivationSystem (normLtOneAddSubgroup j P) t (dualDerivation t) p) (i : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    dualDerivation t i (f ^ p) = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have e : f ^ p = f ^ (q + 1) := by rw [hq]
  rw [e, h.map_pow_succ]
  have e2 : ((q + 1 : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by rw [← hq]; exact polydiscSeries_natCast_char_eq_zero
  rw [e2, zero_mul, zero_mul]

theorem isPBasis_residue_of_norm_det_jacobian_eq_one (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (t : Fin j → G.O)
    (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (h1 : ‖constantCoeff (jacobian fun l => (t l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det‖ = 1) :
    WoundFrames.IsPBasis p (fun l => residue (G.ψ (t l))) := by
  classical
  have hx : WoundFrames.IsPBasis p (fun m => residue (G.ψ (G.u m))) := isPBasis_residue G.opb
  refine isPBasis_of_reducedMonomial_independent _ _ hx ?_
  intro c hc
  choose a b ha hb hab using fun I => exists_residue_eq_mul_inv G hbig (c I)
  have hb0 : ∀ J, residue (G.ψ (b J)) ≠ 0 := fun J h => by
    rw [residue_eq_zero_iff (hb J).le, hb J] at h; exact lt_irrefl _ h
  set d := ∏ J, residue (G.ψ (b J)) with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun J _ => hb0 J
  set α : (Fin j → Fin p) → G.O := fun I => a I * ∏ J ∈ Finset.univ.erase I, b J with hα
  have hαn : ∀ I, ‖G.ψ (α I)‖ ≤ 1 := fun I => by
    simp only [hα, map_mul, map_prod, norm_mul, norm_prod, hb, Finset.prod_const_one, mul_one]
    exact ha I
  have hcd : ∀ I, c I * d = residue (G.ψ (α I)) := fun I => by
    simp only [hα, map_mul, map_prod]
    rw [residue_mul (ha I) (norm_prod_le_one _ _ fun J _ => (hb J).le),
      residue_prod _ _ fun J _ => (hb J).le, hab I, hd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    field_simp [hb0 I]
  have htn : ∀ l, ‖G.ψ (t l)‖ ≤ 1 := fun l => norm_embedding_le_one_of_hasIntegralCoeffs G (ht l)
  set Q : G.O := ∑ I, (∏ m, t m ^ (I m : ℕ)) * α I ^ p with hQ
  have hQ1 : ‖G.ψ Q‖ ≤ 1 := by
    rw [hQ, map_sum]
    refine norm_sum_le_one _ _ fun I _ => ?_
    rw [map_mul, map_pow, map_prod, norm_mul, norm_pow]
    refine mul_le_one₀ (norm_prod_le_one _ _ fun m _ => ?_) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (hαn I))
    rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (htn m)
  have hQ0 : residue (G.ψ Q) = 0 := by
    have e : G.ψ Q = ∑ I, (∏ m, G.ψ (t m) ^ (I m : ℕ)) * G.ψ (α I) ^ p := by
      simp only [hQ, map_sum, map_mul, map_pow, map_prod]
    rw [e, residue_sum_prod_mul_pow htn _ hαn]
    have : ∑ I, reducedMonomial (fun l => residue (G.ψ (t l))) I * (c I * d) ^ p = 0 := by
      simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul, hc, zero_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun I _ => by rw [hcd]; rfl
  have hQs : (Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ normLtOneAddSubgroup j P := by
    refine ⟨(G.O_eq _).1 Q.2, ?_⟩
    rw [← G.iso]; exact (residue_eq_zero_iff hQ1).1 hQ0
  have hind := forall_mem_of_sum_coordMonomial_mul_mem (p := p) (isDerivationSystem_dualDerivation (p := p) ht h1) (j * p) Finset.univ
    (fun (I : Fin j → Fin p) l => (I l : ℕ)) (fun I => ((α I : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p)
    (fun I _ J _ h => funext fun l => Fin.ext (congrFun h l)) (fun I _ l => (I l).2)
    (fun I _ => by
      calc ∑ l, ((I l : ℕ)) ≤ ∑ _l : Fin j, p := Finset.sum_le_sum fun l _ => (I l).2.le
        _ = j * p := by simp)
    (fun i I _ => by
      rw [dualDerivation_pow_char_eq_zero (isDerivationSystem_dualDerivation (p := p) ht h1)]
      exact (normLtOneAddSubgroup j P).zero_mem)
    (by
      have e : ∑ I, coordMonomial (fun l => (t l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun l => (I l : ℕ)) * ((α I : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p =
          (Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        simp only [hQ, coordMonomial]; push_cast; rfl
      rw [e]; exact hQs)
  funext I
  have hsI := supNorm_lt_one_of_pow_mem_normLtOneAddSubgroup ((G.O_eq _).1 (α I).2) (hind I (Finset.mem_univ I))
  have hr : residue (G.ψ (α I)) = 0 := (residue_eq_zero_iff (hαn I)).2 (by rw [G.iso]; exact hsI)
  have := hcd I
  rw [hr] at this
  exact (mul_eq_zero.1 this).resolve_right hd0

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
