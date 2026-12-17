import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupMembership
section
universe u

variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_mul_pow_mem_span_pow_of_mem_adjoin {A : Subalgebra kb Kb} {T : Finset Kb} {f₀ : Kb} (hf₀ : f₀ ∈ T) (h0 : f₀ ≠ 0) {c : Kb}
    (hc : c ∈ Algebra.adjoin kb ((A : Set Kb) ∪ (fun f => f / f₀) '' (T : Set Kb))) :
    ∃ e : ℕ, ∀ e' ≥ e, c * f₀ ^ e' ∈ (Submodule.span A (T : Set Kb)) ^ e' := by
  have hf₀s : f₀ ∈ Submodule.span A (T : Set Kb) := Submodule.subset_span hf₀
  have hA : ∀ a ∈ A, ∀ e' : ℕ, a * f₀ ^ e' ∈ (Submodule.span A (T : Set Kb)) ^ e' := by
    intro a ha e'
    have := Submodule.smul_mem ((Submodule.span A (T : Set Kb)) ^ e') (⟨a, ha⟩ : A)
      (Submodule.pow_mem_pow _ hf₀s e')
    simpa [Algebra.smul_def] using this
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨t, ht, rfl⟩
    · exact ⟨0, fun e' _ => hA x hx e'⟩
    · refine ⟨1, fun e' he' => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he'
      have : t / f₀ * f₀ ^ (1 + k) = t * f₀ ^ k := by
        rw [pow_add, pow_one]; field_simp
      rw [this, add_comm, pow_succ']
      exact Submodule.mul_mem_mul (Submodule.subset_span ht) (Submodule.pow_mem_pow _ hf₀s k)
  | algebraMap r => exact ⟨0, fun e' _ => hA _ (Subalgebra.algebraMap_mem A r) e'⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨max e1 e2, fun e' he' => ?_⟩
    rw [add_mul]
    exact add_mem (h1 e' (le_of_max_le_left he')) (h2 e' (le_of_max_le_right he'))
  | mul x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, fun e' he' => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right e1 e2) he')
    have hk : e2 ≤ k := by omega
    have : x * y * f₀ ^ (e1 + k) = (x * f₀ ^ e1) * (y * f₀ ^ k) := by rw [pow_add]; ring
    rw [this, pow_add]
    exact Submodule.mul_mem_mul (h1 e1 le_rfl) (h2 k hk)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isIntegral_of_mem_normalization {B : Subalgebra kb Kb} {y : Kb} (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B) : IsIntegral B y := by
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ (integralClosure B Kb).restrictScalars kb :=
    Algebra.adjoin_le fun x hx => hx
  exact hle hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_mul_pow_mem_of_mem_normalizedBlowupChart (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) {A : Subalgebra kb Kb} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {T : Finset Kb} (hT : ∀ f ∈ T, f ∈ A)
    {f₀ : Kb} (hf₀ : f₀ ∈ T) (h0 : f₀ ≠ 0) {y : Kb} (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart A (T : Set Kb) f₀) :
    ∃ m : ℕ, ∀ m' ≥ m, y * f₀ ^ m' ∈ A ∧
      y * f₀ ^ m' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure A ((Submodule.span A (T : Set Kb) ^ m' : Submodule A Kb) : Set Kb) := by
  classical
  have hf₀s : f₀ ∈ Submodule.span A (T : Set Kb) := Submodule.subset_span hf₀
  obtain ⟨P, hPm, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isIntegral_of_mem_normalization hy
  have hcoef : ∀ i, ∃ e : ℕ, ∀ e' ≥ e,
      ((P.coeff i : _) : Kb) * f₀ ^ e' ∈ (Submodule.span A (T : Set Kb)) ^ e' :=
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_mul_pow_mem_span_pow_of_mem_adjoin hf₀ h0 (P.coeff i).2
  choose e he using hcoef
  set n := P.natDegree with hndef
  refine ⟨(Finset.range (n + 1)).sup e, fun m' hm' => ?_⟩
  have hmi : ∀ i ≤ n, e i ≤ m' := fun i hi =>
    le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) hm'
  have hcn : ((P.coeff n : _) : Kb) = 1 := by rw [hndef, hPm.coeff_natDegree]; rfl
  have hn : 0 < n := by
    by_contra hn0
    have h00 : n = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm h00
    rw [hP1, Polynomial.eval₂_one] at hP
    exact one_ne_zero hP
  have hicl : y * f₀ ^ m' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure A ((Submodule.span A (T : Set Kb) ^ m' : Submodule A Kb) : Set Kb) := by
    refine ⟨n, fun j => if j ≤ n then ((P.coeff (n - j) : _) : Kb) * f₀ ^ (m' * j) else 0, hn, ?_, ?_⟩
    · intro j
      rw [Submodule.span_eq, ← pow_mul]
      show (if j ≤ n then ((P.coeff (n - j) : _) : Kb) * f₀ ^ (m' * j) else 0) ∈ _
      split_ifs with hj
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [Nat.sub_zero, hcn, mul_zero, pow_zero, one_mul, pow_zero]
          exact Submodule.mem_one.2 ⟨1, map_one _⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj0
          have h1 := Submodule.mul_mem_mul (he (n - (1 + k)) m' (hmi _ (Nat.sub_le _ _)))
            (Submodule.pow_mem_pow _ hf₀s (m' * k))
          rw [← pow_add, ← mul_one_add] at h1
          have : ((P.coeff (n - (1 + k)) : _) : Kb) * f₀ ^ m' * f₀ ^ (m' * k) =
              ((P.coeff (n - (1 + k)) : _) : Kb) * f₀ ^ (m' * (1 + k)) := by
            rw [mul_assoc, ← pow_add, mul_add, mul_one]
          rwa [this] at h1
      · exact zero_mem _
    · rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hndef] at hP
      have hP' : ((P.coeff n : _) : Kb) * y ^ n + ∑ i ∈ Finset.range n, ((P.coeff i : _) : Kb) * y ^ i = 0 := by
        rw [add_comm]; exact hP
      rw [hcn, one_mul] at hP'
      have hs : ∑ i ∈ Finset.range n, (if n - i ≤ n then ((P.coeff (n - (n - i)) : _) : Kb) * f₀ ^ (m' * (n - i))
            else 0) * (y * f₀ ^ m') ^ i =
          f₀ ^ (m' * n) * ∑ i ∈ Finset.range n, ((P.coeff i : _) : Kb) * y ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := le_of_lt (Finset.mem_range.1 hi)
        rw [if_pos (Nat.sub_le _ _), Nat.sub_sub_self hin, mul_pow, ← pow_mul]
        have : f₀ ^ (m' * (n - i)) * f₀ ^ (m' * i) = f₀ ^ (m' * n) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hin]
        calc ((P.coeff i : _) : Kb) * f₀ ^ (m' * (n - i)) * (y ^ i * f₀ ^ (m' * i))
            = ((P.coeff i : _) : Kb) * y ^ i * (f₀ ^ (m' * (n - i)) * f₀ ^ (m' * i)) := by ring
          _ = _ := by rw [this]; ring
      rw [hs, mul_pow, ← pow_mul, mul_comm (y ^ n), ← mul_add, hP', mul_zero]
  refine ⟨?_, hicl⟩
  have hI : ((Submodule.span A (T : Set Kb) ^ m' : Submodule A Kb) : Set Kb) ⊆ A := by
    have hle : Submodule.span A (T : Set Kb) ≤ 1 :=
      Submodule.span_le.2 fun x hx => Submodule.mem_one.2 ⟨⟨x, hT x hx⟩, rfl⟩
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (pow_le_one' hle m' hx)
    rw [← ha]; exact a.2
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.idealIntegralClosure_subset_radicalIn hB hA.2.2 hI hicl).1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.NormalizedBlowupMembership
