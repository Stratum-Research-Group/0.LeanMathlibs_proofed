import Desingularization.SemistableReduction.LevelSubgroups.PointOfSameFiberNorm
import Desingularization.SemistableReduction.LevelSubgroups.OrthonormalFamilies
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

theorem isOrthonormal_snoc {t : ℕ} (b : Fin t → P) (hb : IsOrthonormal K' b) (y : P) (c : Fin t → P)
    (hc : ∀ l, c l ∈ K') (hmin : ∀ c' : Fin t → P, (∀ l, c' l ∈ K') →
      ‖y - ∑ l, c l * b l‖ ≤ ‖y - ∑ l, c' l * b l‖)
    (hd0 : y - ∑ l, c l * b l ≠ 0) (lam : P) (hlamK : lam ∈ K') (hlam : ‖lam‖ = ‖y - ∑ l, c l * b l‖) :
    IsOrthonormal K' (Fin.snoc (α := fun _ => P) b (lam⁻¹ * (y - ∑ l, c l * b l))) := by
  set d := y - ∑ l, c l * b l with hd
  set bn := lam⁻¹ * d with hbn
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  have hbn1 : ‖bn‖ = 1 := by
    rw [hbn, norm_mul, norm_inv, hlam, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd0)]
  refine ⟨fun l => ?_, fun c' hc' l => ?_⟩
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

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

def rowCombination {ι : Type*} {t : ℕ} (A : Fin t → Fin t → P) (hp : Fin t → ι) (v : ι → P) : Fin t → P :=
  fun i => ∑ k, A i k * v (hp k)

theorem exists_orthonormal_extend_inSpan (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {ι : Type*} (v : ι → P) {t : ℕ} (hp : Fin t → ι) (A : Fin t → Fin t → P)
    (hA : ∀ i k, A i k ∈ K') (horth : IsOrthonormal K' (rowCombination A hp v)) (y : ι) :
    ∃ (t' : ℕ) (hp' : Fin t' → ι) (A' : Fin t' → Fin t' → P), (∀ i k, A' i k ∈ K') ∧
      IsOrthonormal K' (rowCombination A' hp' v) ∧ (∀ l, InSpan K' (rowCombination A' hp' v) (rowCombination A hp v l)) ∧
      InSpan K' (rowCombination A' hp' v) (v y) := by
  set f := rowCombination A hp v with hf
  obtain ⟨c, hc, hmin⟩ := exists_best_approximation hK f (v y)
  by_cases hd0 : v y - ∑ l, c l * f l = 0
  · exact ⟨t, hp, A, hA, horth, fun l => inSpan_self f l, c, hc, by rw [← sub_eq_zero]; exact hd0⟩
  obtain ⟨lam, hlamK, hlam⟩ := hval ‖v y - ∑ l, c l * f l‖ (norm_nonneg _)
  have hlam0 : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlam; exact hd0 (norm_eq_zero.1 hlam.symm)
  set A' : Fin (t + 1) → Fin (t + 1) → P := Fin.snoc (α := fun _ => Fin (t + 1) → P)
    (fun i => Fin.snoc (α := fun _ => P) (A i) 0)
    (Fin.snoc (α := fun _ => P) (fun k => -(lam⁻¹ * ∑ l, c l * A l k)) lam⁻¹) with hA'
  set hp' : Fin (t + 1) → ι := Fin.snoc (α := fun _ => ι) hp y with hhp'
  have key : rowCombination A' hp' v = Fin.snoc (α := fun _ => P) f (lam⁻¹ * (v y - ∑ l, c l * f l)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [rowCombination, Fin.snoc_last, hA', hhp', Fin.sum_univ_castSucc, Fin.snoc_castSucc]
      rw [hf]; simp only [rowCombination]
      rw [mul_sub, Finset.mul_sum]
      have e : ∑ i, lam⁻¹ * (c i * ∑ k, A i k * v (hp k)) =
          ∑ x, (lam⁻¹ * ∑ l, c l * A l x) * v (hp x) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    · simp only [rowCombination, Fin.snoc_castSucc, hA', hhp', Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul,
        add_zero]
      rfl
  have hA'K : ∀ i k, A' i k ∈ K' := by
    intro i k
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [hA', Fin.snoc_last]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]; exact K'.inv_mem hlamK
      · rw [Fin.snoc_castSucc]
        exact K'.neg_mem (K'.mul_mem (K'.inv_mem hlamK) (K'.sum_mem fun l _ => K'.mul_mem (hc l) (hA l k)))
    · simp only [hA', Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]; exact K'.zero_mem
      · rw [Fin.snoc_castSucc]; exact hA i k
  refine ⟨t + 1, hp', A', hA'K, ?_, fun l => ?_, ?_⟩
  · rw [key]; exact isOrthonormal_snoc f horth (v y) c hc hmin hd0 lam hlamK hlam
  · rw [key]
    have := inSpan_self (K' := K') (Fin.snoc (α := fun _ => P) f (lam⁻¹ * (v y - ∑ l, c l * f l)))
      (Fin.castSucc l)
    rwa [Fin.snoc_castSucc] at this
  · rw [key]
    refine ⟨Fin.snoc (α := fun _ => P) c lam, fun l => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) l
      · rw [Fin.snoc_last]; exact hlamK
      · rw [Fin.snoc_castSucc]; exact hc i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]; ring

theorem exists_orthonormal_rowCombination_inSpan (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    {ι : Type*} (v : ι → P) : ∀ (r : ℕ) (h : Fin r → ι),
    ∃ (t : ℕ) (hp : Fin t → ι) (A : Fin t → Fin t → P), (∀ i k, A i k ∈ K') ∧
      IsOrthonormal K' (rowCombination A hp v) ∧ ∀ s, InSpan K' (rowCombination A hp v) (v (h s)) := by
  intro r
  induction r with
  | zero => intro h; exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      ⟨fun l => l.elim0, fun _ _ l => l.elim0⟩, fun s => s.elim0⟩
  | succ r ih =>
    intro h
    obtain ⟨t, hp, A, hA, ho, hsp⟩ := ih (fun i => h (Fin.castSucc i))
    obtain ⟨t', hp', A', hA', ho', hold, hy⟩ := exists_orthonormal_extend_inSpan hK hval v hp A hA ho (h (Fin.last r))
    exact ⟨t', hp', A', hA', ho', fun s => Fin.lastCases hy (fun i => (hsp i).trans hold) s⟩

end

end Desingularization.SemistableReduction.AnalyticFrames.TotalDegreeTruncation
