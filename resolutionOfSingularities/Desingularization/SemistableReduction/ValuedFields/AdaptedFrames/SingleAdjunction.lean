import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LinearRestrictedSeries
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthogonalBestApproximation
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma mem_of_mem_span {V : Submodule K' P} {t : ℕ} {b : Fin t → P} (hbV : ∀ l, b l ∈ V) {z : P}
    (hz : InSpan K' b z) : z ∈ V := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact V.sum_mem fun l _ => V.smul_mem (⟨a l, ha l⟩ : K') (hbV l)

theorem of_adjoin_single (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {V : Submodule K' P} {t : ℕ} (b : Fin t → P) (hb : IsOrthogonal K' b) (hbV : ∀ l, b l ∈ V) (y : P)
    (hy : y ∈ V) : ∃ (t' : ℕ) (ht : t ≤ t') (b' : Fin t' → P), (∀ l, b' (Fin.castLE ht l) = b l) ∧
      IsOrthogonal K' b' ∧ (∀ l, b' l ∈ V) ∧ InSpan K' b' y := by
  obtain ⟨c, hc, hmin⟩ := exists_bestApproximation hK b y
  set d := y - ∑ l, c l * b l with hd
  by_cases hd0 : d = 0
  · refine ⟨t, le_rfl, b, fun l => rfl, hb, hbV, c, hc, ?_⟩
    rw [← sub_eq_zero]; exact hd0
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖d‖ (norm_nonneg _)
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  set bn := lam⁻¹ * d with hbn
  have hdV : d ∈ V := V.sub_mem hy (V.sum_mem fun l _ => V.smul_mem (⟨c l, hc l⟩ : K') (hbV l))
  have hbnV : bn ∈ V := V.smul_mem (⟨lam⁻¹, K'.inv_mem hlamK⟩ : K') hdV
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨t + 1, Nat.le_succ t, Fin.snoc b bn, fun l => ?_, ⟨fun l => ?_, fun c' hc' l => ?_⟩,
    fun l => ?_, ?_⟩
  · exact Fin.snoc_castSucc (α := fun _ => P) _ _ _
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last, hbn1]
    · rw [Fin.snoc_castSucc]; exact hb.1 i
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set s := ∑ i : Fin t, c' (Fin.castSucc i) * b i
    set γ := c' (Fin.last t)
    have hγK : γ ∈ K' := hc' _
    have hγ : ‖γ‖ ≤ ‖s + γ * bn‖ := by
      by_cases hγ0 : γ = 0
      · rw [hγ0, norm_zero]; exact norm_nonneg _
      have e : s + γ * bn = (γ * lam⁻¹) * (y - ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l) := by
        have : ∑ l, (c l - lam * γ⁻¹ * c' (Fin.castSucc l)) * b l =
            ∑ l, c l * b l - lam * γ⁻¹ * s := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hbn]
        field_simp
        rw [hd]; ring
      have hmin' := hmin (fun l => c l - lam * γ⁻¹ * c' (Fin.castSucc l))
        (fun l => K'.sub_mem (hc l) (K'.mul_mem (K'.mul_mem hlamK (K'.inv_mem hγK)) (hc' _)))
      rw [e, norm_mul, norm_mul, norm_inv, hlam]
      calc ‖γ‖ = ‖γ‖ * ‖d‖⁻¹ * ‖d‖ := by field_simp [norm_ne_zero_iff.2 hd0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin' (by positivity)
    have hs : ‖s‖ ≤ ‖s + γ * bn‖ := by
      have : ‖s‖ = ‖(s + γ * bn) + -(γ * bn)‖ := by congr 1; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg, norm_mul, hbn1, mul_one]; exact hγ
    refine Fin.lastCases ?_ (fun i => ?_) l
    · exact hγ
    · exact (hb.2 (fun i => c' (Fin.castSucc i)) (fun i => hc' _) i).trans hs
  · refine Fin.lastCases ?_ (fun i => ?_) l
    · rw [Fin.snoc_last]; exact hbnV
    · rw [Fin.snoc_castSucc]; exact hbV i
  · refine ⟨Fin.snoc (α := fun _ => P) c lam, fun l => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [Fin.snoc_last]; exact hlamK
      · rw [Fin.snoc_castSucc]; exact hc i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hbn, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hd]; ring

theorem of_extension_eq (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {V : Submodule K' P} : ∀ (n : ℕ) (w : Fin n → P), (∀ i, w i ∈ V) → ∀ (t : ℕ) (b : Fin t → P),
    IsOrthogonal K' b → (∀ l, b l ∈ V) → ∃ (t' : ℕ) (ht : t ≤ t') (b' : Fin t' → P),
      (∀ l, b' (Fin.castLE ht l) = b l) ∧ IsOrthogonal K' b' ∧ (∀ l, b' l ∈ V) ∧ ∀ i, InSpan K' b' (w i) := by
  intro n
  induction n with
  | zero => intro w _ t b hb hbV; exact ⟨t, le_rfl, b, fun l => rfl, hb, hbV, fun i => i.elim0⟩
  | succ n ih =>
    intro w hw t b hb hbV
    obtain ⟨t₁, ht₁, b₁, he₁, hb₁, hbV₁, hsp₁⟩ := ih (fun i => w (Fin.castSucc i)) (fun i => hw _) t b hb hbV
    obtain ⟨t₂, ht₂, b₂, he₂, hb₂, hbV₂, hy⟩ := of_adjoin_single hK hval b₁ hb₁ hbV₁ (w (Fin.last n)) (hw _)
    refine ⟨t₂, ht₁.trans ht₂, b₂, fun l => ?_, hb₂, hbV₂, fun i => ?_⟩
    · rw [← he₁ l, ← he₂]; rfl
    · refine Fin.lastCases hy (fun i => ?_) i
      refine (hsp₁ i).trans fun l => ?_
      rw [← he₂ l]; exact mem_span_self b₂ _

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
