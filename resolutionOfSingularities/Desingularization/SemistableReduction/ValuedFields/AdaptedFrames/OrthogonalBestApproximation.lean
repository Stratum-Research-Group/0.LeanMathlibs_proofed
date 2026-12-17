import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.JacobianAdjugateBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BestApproximation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P)

def IsOrthogonal {t : ℕ} (b : Fin t → P) : Prop :=
  (∀ l, ‖b l‖ ≤ 1) ∧ ∀ c : Fin t → P, (∀ l, c l ∈ K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * b l‖

def InSpan {t : ℕ} (b : Fin t → P) (z : P) : Prop :=
  ∃ a : Fin t → P, (∀ l, a l ∈ K') ∧ z = ∑ l, a l * b l

variable {K'}

lemma InSpan.trans {t t' : ℕ} {b : Fin t → P} {b' : Fin t' → P} {z : P} (hz : InSpan K' b z)
    (hb : ∀ l, InSpan K' b' (b l)) : InSpan K' b' z := by
  choose a' ha' hb' using hb
  obtain ⟨a, ha, rfl⟩ := hz
  refine ⟨fun k => ∑ l, a l * a' l k, fun k => K'.sum_mem fun l _ => K'.mul_mem (ha l) (ha' l k), ?_⟩
  simp_rw [Finset.sum_mul, hb', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma mem_span_self {t : ℕ} (b : Fin t → P) (l : Fin t) : InSpan K' b (b l) := by
  classical
  refine ⟨Pi.single l 1, fun m => ?_, ?_⟩
  · by_cases h : m = l
    · subst h; simp [K'.one_mem]
    · simp [Pi.single_apply, h, K'.zero_mem]
  · rw [Finset.sum_eq_single l (fun m _ hm => by simp [Pi.single_apply, hm]) (by simp)]
    simp

lemma norm_projection_eq_one (z : P) : ‖(fun _ : Fin 1 => z)‖ = ‖z‖ := pi_norm_const z

theorem exists_bestApproximation (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') {t : ℕ} (b : Fin t → P) (y : P) :
    ∃ c : Fin t → P, (∀ l, c l ∈ K') ∧ ∀ c' : Fin t → P, (∀ l, c' l ∈ K') →
      ‖y - ∑ l, c l * b l‖ ≤ ‖y - ∑ l, c' l * b l‖ := by
  obtain ⟨c, hc⟩ := BestApproximation.isBestApproximation K' hK t (fun l _ => b l) (fun _ : Fin 1 => y)
  have conv : ∀ c : Fin t → K', ((fun _ : Fin 1 => y) - ∑ i, (c i : P) • (fun _ : Fin 1 => b i)) =
      fun _ => y - ∑ i, (c i : P) * b i := by
    intro c; funext x; simp [Finset.sum_apply]
  refine ⟨fun l => c l, fun l => (c l).2, fun c' hc' => ?_⟩
  have := hc (fun l => ⟨c' l, hc' l⟩)
  rw [conv, conv, norm_projection_eq_one, norm_projection_eq_one] at this
  exact this
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {AA : Subring P}

theorem orthogonal_insert (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') (hKA : K'.toSubring ≤ AA)
    (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) {t : ℕ} (b : Fin t → P) (hb : IsOrthogonal K' b)
    (hbA : ∀ l, b l ∈ AA) (y : P) (hy : y ∈ AA) :
    ∃ (t' : ℕ) (b' : Fin t' → P), IsOrthogonal K' b' ∧ (∀ l, b' l ∈ AA) ∧ (∀ l, InSpan K' b' (b l)) ∧
      InSpan K' b' y := by
  obtain ⟨c, hc, hmin⟩ := exists_bestApproximation hK b y
  set d := y - ∑ l, c l * b l with hd
  by_cases hd0 : d = 0
  · refine ⟨t, b, hb, hbA, fun l => mem_span_self b l, c, hc, ?_⟩
    rw [← sub_eq_zero]; exact hd0
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖d‖ (norm_nonneg _)
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  set bn := lam⁻¹ * d with hbn
  have hdA : d ∈ AA := AA.sub_mem hy (AA.sum_mem fun l _ => AA.mul_mem (hKA (hc l)) (hbA l))
  have hbnA : bn ∈ AA := AA.mul_mem (hKA (K'.inv_mem hlamK)) hdA
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨t + 1, Fin.snoc b bn, ⟨fun l => ?_, fun c' hc' l => ?_⟩, fun l => ?_, fun l => ?_, ?_⟩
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
    · rw [Fin.snoc_last]; exact hbnA
    · rw [Fin.snoc_castSucc]; exact hbA i
  · have := mem_span_self (K' := K') (Fin.snoc (α := fun _ => P) b bn) (Fin.castSucc l)
    rwa [Fin.snoc_castSucc] at this
  · refine ⟨Fin.snoc (α := fun _ => P) c lam, fun l => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [Fin.snoc_last]; exact hlamK
      · rw [Fin.snoc_castSucc]; exact hc i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hbn, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, hd]; ring

theorem orthogonal_basis (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') (hKA : K'.toSubring ≤ AA)
    (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) : ∀ (s : ℕ) (m : Fin s → P), (∀ i, m i ∈ AA) →
    ∃ (t : ℕ) (b : Fin t → P), IsOrthogonal K' b ∧ (∀ l, b l ∈ AA) ∧ ∀ i, InSpan K' b (m i) := by
  intro s
  induction s with
  | zero => intro m _; exact ⟨0, Fin.elim0, ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩,
      fun l => l.elim0, fun i => i.elim0⟩
  | succ s ih =>
    intro m hm
    obtain ⟨t, b, hb, hbA, hsp⟩ := ih (fun i => m (Fin.castSucc i)) fun i => hm _
    obtain ⟨t', b', hb', hbA', hbb, hy⟩ := orthogonal_insert hK hKA hval b hb hbA (m (Fin.last s)) (hm _)
    refine ⟨t', b', hb', hbA', fun i => ?_⟩
    refine Fin.lastCases hy (fun i => (hsp i).trans hbb) i
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
