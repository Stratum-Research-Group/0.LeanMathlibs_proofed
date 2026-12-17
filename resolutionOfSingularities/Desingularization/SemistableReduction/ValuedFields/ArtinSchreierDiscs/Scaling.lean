import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateChange
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.EtaleJacobianLift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArtinSchreierShift
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isBounded_map {g : P →+* P} (hg : iso g) {f : series j P} (hf : IsBounded f) : IsBounded (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [MvPowerSeries.coeff_map, hg]; exact hC I⟩

lemma conj_beta {w : Fin j → series j P} (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : iso g) (hinj : ∀ f f' : series j P, IsBounded f → IsBounded f' →
      subst (fun l => map g (w l)) f = subst (fun l => map g (w l)) f' → f = f')
    {β' : Fin j → series j P} (hβ' : ∀ m, IsBounded (β' m)) {τ τ₁ : Fin j → series j P} (hτ : IsAutomorphism τ) (hτ₁ : IsAutomorphism τ₁)
    (h1 : ∀ m, comparison τ (w m) = subst (fun l => map g (w l)) (τ₁ m))
    (h2 : ∀ m, comparison τ (subst w (β' m)) = map g (subst w (β' m))) (m : Fin j) :
    comparison τ₁ (β' m) = map g (β' m) := by
  obtain ⟨ρ, h0, h1', -, a₁, -⟩ := admissible_three hτ hτ₁ hτ
  apply hinj _ _ (hasBoundedCoeffs_comp a₁ h0 h1'.le (hβ' m)) (isBounded_map hg (hβ' m))
  rw [← wellFounded_comparison hw hg hτ hτ₁ h1 (hβ' m), h2 m, subst_map (fun l => (hw l).2) g]

lemma eval_subst {x : Fin j → P} (hx : IsInDomain x) {G : Fin j → series j P} (hG : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0)
    {F : series j P} (hF : IntegralityCondition F) : evalAt x (subst G F) = evalAt (fun m => evalAt x (G m)) F :=
  (recenter_subst hx hG hF).2

lemma eval_mem_domain {x : Fin j → P} (hx : IsInDomain x) {G : Fin j → series j P} (hG : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0) :
    IsInDomain fun m => evalAt x (G m) := fun m => (recenter_isIntegral hx (hG m).1).2.2.2 (hG m).2

lemma tower_surjective {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : towerOfExtensions.{u} p) (hM : IsMaximallyComplete P) {r : ℕ} {w : Fin j → series j P}
    (hw : IsTower p r w) {z : Fin j → P} (hz : IsInDomain z) : ∃ a, IsInDomain a ∧ ∀ m, evalAt a (w m) = z m := by
  have h := ((hTL j P hM r w hw).2.2.2 P (RingHom.id P) (fun x => rfl)).2.2 hM.ac z hz
  simp only [map_id, RingHom.id_apply] at h
  have hne : {a | IsInDomain a ∧ ∀ m, evalAt a (w m) = z m}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Set.encard_empty] at h
    have : (p ^ r : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact this (by exact_mod_cast h.symm)
  obtain ⟨a, ha, haz⟩ := hne
  exact ⟨a, ha, haz⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma pderiv_C_mul (b : Fin j) (κ : P) (f : series j P) : pairing b (C κ * f) = C κ * pairing b f := by
  ext K; simp only [SeriesComposition.coeff_pderiv, coeff_C_mul]; ring

lemma jacobian_C_mul (κ : P) (β' : Fin j → series j P) : jacobian (fun m => C κ * β' m) = C (κ ^ j) * jacobian β' := by
  unfold jacobian
  have : (Matrix.of fun a b => pairing b (C κ * β' a)) = (C κ : series j P) • Matrix.of fun a b => pairing b (β' a) := by
    ext a b; simp [pderiv_C_mul]
  rw [this, Matrix.det_smul, Fintype.card_fin, map_pow]

lemma eval_jacobian_C_mul {y : Fin j → P} (hy : IsInDomain y) {κ : P} (hκ : κ ≠ 0) {β' : Fin j → series j P}
    (hβ' : ∀ m, IsBounded (β' m)) (h : evalAt y (jacobian β') ≠ 0) : evalAt y (jacobian fun m => C κ * β' m) ≠ 0 := by
  rw [jacobian_C_mul, eval_mul hy (hasBoundedCoeffs_C _) (lift_isBounded_jacobian β' hβ'), eval_C]
  exact mul_ne_zero (pow_ne_zero _ hκ) h

lemma scale_isIntegral {β' : Fin j → series j P} {Cb : ℝ} (hCb : ∀ m I, ‖coeff I (β' m)‖ ≤ Cb) {κ : P}
    (hκ : ‖κ‖ * Cb ≤ 1) (hκ0 : 0 ≤ Cb) (m : Fin j) : IntegralityCondition (C κ * β' m) := fun I => by
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hCb m I) (norm_nonneg _)).trans hκ

lemma scale_line {U : Fin j → PowerSeries P} (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    {β' : Fin j → series j P} {i : Fin j} {lam κ : P}
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) (m : Fin j) :
    (subst U (C κ * β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (C κ * β' m)) + if m = i then PowerSeries.C (κ * lam) * PowerSeries.X else 0 := by
  rw [subst_mul (hasSubst hU0), subst_C, hline m, map_mul, constantCoeff_C]
  have hC : (C κ : MvPowerSeries Unit P) = PowerSeries.C κ := rfl
  rw [hC]
  split_ifs
  · simp only [map_mul]; ring
  · simp only [map_mul]; ring

lemma scale_conj {g : P →+* P} {τ : Fin j → series j P} {β' : Fin j → series j P} {κ : P} (hκ : g κ ≠ 0)
    (h : ∀ m, comparison τ (β' m) = map g (β' m)) (m : Fin j) :
    comparison τ (C κ * β' m) = C (κ / g κ) * map g (C κ * β' m) := by
  rw [SeriesComposition.comp_C_mul, h m, map_mul, map_C, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hκ]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
