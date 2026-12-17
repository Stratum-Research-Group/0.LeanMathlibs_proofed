import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FrameBlockNorm
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {S' : ChartPredatum p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
  (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
include hi honto hsph

lemma order_le {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) {x : Fin j → Q} (hx : IsInDomain x)
    (c : Fin r' → Q) {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ∀ a, ‖c a‖ ≤ ρ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, c a • fiberAt hj x (map i (Element S hj (A a) h))) ≤ ρ := by
  apply SeriesComposition.supNorm_le hρ
  intro I
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [MvPowerSeries.coeff_smul, coeff_fiberAt, valuationCoeff_map, norm_mul]
  have hg := frame_isIntegral honto hF a I
  have h1 : ‖evalAt x (map i (coordinateValuation hj (Element S hj (A a) h) I))‖ ≤ 1 :=
    (SeriesComposition.norm_eval_le (fun m => (hx m).le) _ (hasBoundedCoeffs_map i hi hg.isBounded)).trans
      ((supNorm_map i hi _).trans_le (SeriesComposition.supNorm_le zero_le_one hg))
  calc ‖c a‖ * _ ≤ ρ * 1 := mul_le_mul (hc a) h1 (norm_nonneg _) hρ
    _ = ρ := mul_one ρ

lemma le_order {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) {x : Fin j → Q} (hx : IsInDomain x)
    (c : Fin r' → Q) (a0 : Fin r') :
    ‖c a0‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ a, c a • fiberAt hj x (map i (Element S hj (A a) h))) := by
  classical
  set E : Fin r' → series n P := fun a => Element S hj (A a) h with hE
  have hEb : ∀ a, IsBounded (E a) := fun a => hasBoundedCoeffs_element (fun l => hF.bA a l) h
  set Fx := ∑ a, c a • fiberAt hj x (map i (E a)) with hFx
  have hFxb : IsBounded Fx := SeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ =>
    SeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj hx (hasBoundedCoeffs_map i hi (hEb a)))
  set bnd := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm Fx with hbnd
  by_contra hlt; push_neg at hlt
  haveI : Nonempty (Fin r') := ⟨a0⟩
  obtain ⟨a1, ha1⟩ := Finite.exists_max fun a => ‖c a‖
  have hM0 : bnd < ‖c a1‖ := hlt.trans_le (ha1 a0)
  have hbnd0 : 0 ≤ bnd := SeriesComposition.supNorm_nonneg _
  have hc1 : c a1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hM0; linarith
  set d : Fin r' → Q := fun a => c a / c a1 with hd
  have hd1 : ∀ a, ‖d a‖ ≤ 1 := fun a => by
    rw [hd]; simp only; rw [norm_div, div_le_one (norm_pos_iff.2 hc1)]; exact ha1 a
  have hda1 : d a1 = 1 := by rw [hd]; simp only; exact div_self hc1
  set g : Fin r' → (valuationVector n j →₀ ℕ) → series j P := fun a I => coordinateValuation hj (E a) I with hg
  have hgI : ∀ a I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g a I) := fun a I => frame_isIntegral honto hF a I
  have hcoef : ∀ I, coeff I Fx = ∑ a, c a * evalAt x (map i (g a I)) := fun I => by
    rw [hFx, map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [MvPowerSeries.coeff_smul, coeff_fiberAt, valuationCoeff_map]
  obtain ⟨ρx, hρ0, hρ1, hρx⟩ := SeriesComposition.exists_radius hx
  set s := max (bnd / ‖c a1‖) ρx with hs
  have hs1 : s < 1 := max_lt ((div_lt_one (norm_pos_iff.2 hc1)).2 hM0) hρ1
  have hs0 : 0 ≤ s := le_max_of_le_right hρ0
  set e : Fin r' → (valuationVector n j →₀ ℕ) → P := fun a I => constantCoeff (g a I) with he
  have hQ : ∀ I, ‖∑ a, i (e a I) * d a‖ ≤ s := by
    intro I
    have h1 : ‖∑ a, d a * evalAt x (map i (g a I))‖ ≤ bnd / ‖c a1‖ := by
      have e1 : ∑ a, d a * evalAt x (map i (g a I)) = (∑ a, c a * evalAt x (map i (g a I))) / c a1 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by rw [hd]; ring
      rw [e1, ← hcoef, norm_div]
      exact div_le_div_of_nonneg_right (SeriesComposition.norm_coeff_le_supNorm hFxb I) (norm_nonneg _)
    have h2 : ‖∑ a, d a * (evalAt x (map i (g a I)) - i (e a I))‖ ≤ ρx := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun a _ => ?_
      rw [norm_mul]
      have := evalAt_sub_const (isIntegral_map i hi (hgI a I)) hρ0 hρ1 hρx
      rw [constantCoeff_map] at this
      calc ‖d a‖ * _ ≤ 1 * ρx := mul_le_mul (hd1 a) this (norm_nonneg _) zero_le_one
        _ = ρx := one_mul ρx
    have e2 : ∑ a, i (e a I) * d a =
        ∑ a, d a * evalAt x (map i (g a I)) - ∑ a, d a * (evalAt x (map i (g a I)) - i (e a I)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e2, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]; exact max_le_max h1 h2
  let ιx := ULift.{u} ((valuationVector n j →₀ ℕ) ⊕ (Fin r' ⊕ Unit))
  let α : ιx → P := fun u => match u.down with
    | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 1
  let β : ιx → Fin r' → P := fun u => match u.down with
    | Sum.inl I => fun a => e a I
    | Sum.inr (Sum.inl a) => fun b => if b = a then 1 else 0
    | Sum.inr (Sum.inr _) => fun b => if b = a1 then 1 else 0
  let ρ : ιx → ℝ := fun u => match u.down with
    | Sum.inl _ => s | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 0
  obtain ⟨lam, hlam⟩ := affine_descent hsph i hi r' α β ρ ⟨d, fun u => by
    rcases u with ⟨I | a | ⟨⟩⟩
    · simp only [α, β, ρ, map_zero, zero_sub, norm_neg]; exact hQ I
    · simp only [α, β, ρ, map_zero, zero_sub, norm_neg, apply_ite i, map_one, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hd1 a
    · simp only [α, β, ρ, map_one, apply_ite i, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hda1, sub_self, norm_zero, le_refl]⟩
  have hl1 : lam a1 = 1 := by
    have := hlam ⟨Sum.inr (Sum.inr ())⟩
    simp only [α, β, ρ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    have h0 := norm_le_zero_iff.1 this
    exact (sub_eq_zero.1 h0).symm
  have hlI : ∀ I, ‖∑ a, e a I * lam a‖ ≤ s := fun I => by
    have := hlam ⟨Sum.inl I⟩
    simpa only [α, β, ρ, zero_sub, norm_neg] using this
  have h0D : IsInDomain (0 : Fin j → P) := fun m => by simp
  have hblk : blockBound S hj 0 (fun l => ∑ a, lam a * evalAt 0 (A a l)) h ≤ s := by
    rw [blockNorm_frame h0D hF.bA]
    apply SeriesComposition.supNorm_le hs0
    intro I
    rw [map_sum]
    have e3 : ∑ a, coeff I (lam a • fiberAt hj 0 (Element S hj (A a) h)) = ∑ a, e a I * lam a :=
      Finset.sum_congr rfl fun a _ => by rw [MvPowerSeries.coeff_smul, coeff_fiberAt, eval_zero_point]; ring
    rw [e3]; exact hlI I
  have := (hF.on 0 h0D lam s hs0).1 hblk a1
  rw [hl1, norm_one] at this; linarith

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
