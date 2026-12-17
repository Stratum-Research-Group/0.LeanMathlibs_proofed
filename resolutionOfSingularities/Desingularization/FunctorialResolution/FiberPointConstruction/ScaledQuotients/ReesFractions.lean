import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.TensorBaseChange
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ReesFractions
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

open scoped nonZeroDivisors

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isIntegralOverSubmodule_of_mem {N : Submodule A K} {x : K} (hx : x ∈ N) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  refine ⟨0, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · show (if i = 1 then -x else 0) ∈ N ^ i
    split_ifs with h
    · subst h; rw [pow_one]; exact N.neg_mem hx
    · exact Submodule.zero_mem _
  · simp

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isIntegral_mul_of_isIntegralOverSubmodule (R : Subalgebra A K) {N : Submodule A K} {x u : K} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x)
    (hN : ∀ i, ∀ y ∈ N ^ i, y * u ^ i ∈ R) : IsIntegral R (x * u) := by
  classical
  refine hx.elim fun n hn => hn.elim fun a ha => ?_
  let b : ℕ → R := fun i => ⟨a i * u ^ i, hN i (a i) (ha.1 i)⟩
  refine ⟨Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (b (i + 1)) * Polynomial.X ^ (n - i),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - i < n + 1))
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow]
    have E := congrArg (fun w => u ^ (n + 1) * w) ha.2
    simp only [mul_zero, mul_add, Finset.mul_sum] at E
    rw [← E]
    congr 1
    · rw [mul_pow, mul_comm]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
      show a (i + 1) * u ^ (i + 1) * (x * u) ^ (n - i) = _
      rw [show n + 1 = (i + 1) + (n - i) by omega, pow_add, mul_pow]
      ring

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin (A : Type u) [CommRing A] [Algebra A K] {ι : Type*} (cc : ι → K) (c : K) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun m => m * Ring.inverse c) '' Set.range cc)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_blowupChartAdjoin {ι : Type*} (cc : ι → K) (c : K) : ∀ (n : ℕ) (x : K),
    x ∈ Submodule.span A (Set.range cc) ^ n → x * Ring.inverse c ^ n ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A cc c
  | 0, x, hx => by
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [pow_zero, mul_one]
    exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · have h1 := mul_inverse_pow_mem_blowupChartAdjoin cc c n y hy
      have h2 : z * Ring.inverse c ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A cc c := by
        induction hz using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨j, rfl⟩ := hw
          exact Algebra.subset_adjoin (Or.inr ⟨cc j, ⟨j, rfl⟩, rfl⟩)
        | zero => rw [zero_mul]; exact zero_mem _
        | add w w' _ _ h h' => rw [add_mul]; exact add_mem h h'
        | smul a w _ h => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ h a
      have e : y * z * Ring.inverse c ^ (n + 1) = (y * Ring.inverse c ^ n) * (z * Ring.inverse c) := by ring
      rw [e]
      exact Subalgebra.mul_mem _ h1 h2
    · rw [add_mul]; exact add_mem hy hz

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_eq_integralClosure_blowupChartAdjoin (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) :
    C.chartAlgebra i = (integralClosure (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A C.chartGenerator (C.chartGenerator i)) K).restrictScalars A := rfl

variable {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_firstChart_of_mem_reesComponent (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (n : ℕ) {x : K}
    (hx : x ∈ Q.piece (n, n)) : x * Ring.inverse (C.chartGenerator i) ^ n ∈ C.chartAlgebra i := by
  have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Submodule.span A (Set.range C.chartGenerator) ^ n) x := by
    have h0 : x ∈ (Q.piece (n, n) : Set K) := hx
    rw [hQ.2] at h0
    have e : 𝔈 ^ (n + n) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ n = Submodule.span A (Set.range C.chartGenerator) ^ n := by
      rw [hcc, mul_pow, mul_pow, ← mul_assoc, ← pow_add]
    rw [← e]
    exact h0
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.firstChart_eq_integralClosure_blowupChartAdjoin, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  refine _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isIntegral_mul_of_isIntegralOverSubmodule _ h1 (fun j y hy => ?_)
  rw [← pow_mul] at hy
  rw [← pow_mul]
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_blowupChartAdjoin C.chartGenerator (C.chartGenerator i) (n * j) y hy

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_reesComponent_of_mem_pow (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {n : ℕ} {x : K} (hx : x ∈ 𝔈 ^ n) : x ∈ Q.piece (n, 0) := by
  show x ∈ (Q.piece (n, 0) : Set K)
  rw [hQ.2]
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (n + 0) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ 0) x
  rw [add_zero, pow_zero, mul_one]
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isIntegralOverSubmodule_of_mem hx

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_algebraMap_pow_mem_reesComponent (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {w : K} (hw : w ∈ 𝔈) {g : A} (hg : g ∈ IS) :
    ∀ n : ℕ, (w * algebraMap A K g) ^ n ∈ Q.piece (0, n)
  | 0 => by rw [pow_zero]; exact Q.one_mem_piece
  | n + 1 => by
    have h1 : w * algebraMap A K g ∈ Q.piece (0, 1) := by
      show _ ∈ (Q.piece (0, 1) : Set K)
      rw [hQ.2]
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (0 + 1) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ 1) _
      rw [zero_add, pow_one, pow_one]
      exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isIntegralOverSubmodule_of_mem (Submodule.mul_mem_mul hw (Submodule.mem_map_of_mem hg))
    have h := Q.mul_mem_piece (0, n) (0, 1) _ _ (mul_algebraMap_pow_mem_reesComponent hQ hw hg n) h1
    rw [pow_succ]
    have e : ((0, n) + (0, 1) : ℕ × ℕ) = (0, n + 1) := by simp
    exact e ▸ h

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_fraction_of_reesDatum (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (y : K) :
    ∃ ν, ∃ x₁ ∈ Q.piece ν, ∃ x₂ ∈ Q.piece ν, IsUnit x₂ ∧ y * x₂ = x₁ := by
  obtain ⟨n, x₁, x₂, h₁, h₂, hu, e⟩ := hR.2.2.2.2.2.2.2.2 y
  exact ⟨(n, 0), x₁, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_reesComponent_of_mem_pow hR.2.2.1 h₁, x₂, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_reesComponent_of_mem_pow hR.2.2.1 h₂, hu, e⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_blowupChartAdjoin (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i))
    (y : K) : ∃ a ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A C.chartGenerator (C.chartGenerator i), ∃ s ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.blowupChartAdjoin A C.chartGenerator (C.chartGenerator i), IsUnit s ∧ y * s = a := by
  obtain ⟨n, x₁, x₂, h₁, h₂, hu2, e⟩ := hR.2.2.2.2.2.2.2.2 y
  obtain ⟨w, hw, hwu⟩ := hR.2.2.2.2.1
  obtain ⟨g, hg, hgu⟩ := hR.2.2.2.2.2.1
  have hwg : w * algebraMap A K g ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS := Submodule.mul_mem_mul hw (Submodule.mem_map_of_mem hg)
  have key : ∀ x ∈ 𝔈 ^ n, x * (w * algebraMap A K g) ^ n ∈ Submodule.span A (Set.range C.chartGenerator) ^ n := by
    intro x hx
    rw [hcc, mul_pow]
    exact Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ hwg n)
  refine ⟨x₁ * (w * algebraMap A K g) ^ n * Ring.inverse (C.chartGenerator i) ^ n, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_blowupChartAdjoin _ _ n _ (key _ h₁),
    x₂ * (w * algebraMap A K g) ^ n * Ring.inverse (C.chartGenerator i) ^ n, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_blowupChartAdjoin _ _ n _ (key _ h₂), ?_, ?_⟩
  · exact (hu2.mul ((hwu.mul hgu).pow n)).mul (hu.ringInverse.pow n)
  · rw [← e]; ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_mono {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] {S T : Subalgebra R L} (hST : S ≤ T)
    (h : ∀ y : L, ∃ a ∈ S, ∃ s ∈ S, IsUnit s ∧ y * s = a) (y : L) : ∃ a ∈ T, ∃ s ∈ T, IsUnit s ∧ y * s = a := by
  obtain ⟨a, ha, s, hs, hu, e⟩ := h y
  exact ⟨a, hST ha, s, hST hs, hu, e⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_unit_fraction_map_firstChart {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] {φ : K →+* KB}
    {QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB} (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {𝔈B : Submodule B KB} {IS' : Ideal B}
    (hRB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum QB 𝔈B IS') (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hcc : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i))
    (y : KB) : ∃ a ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K)), ∃ s ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K)),
      IsUnit s ∧ y * s = a := by
  obtain ⟨n, x₁, x₂, h₁, h₂, hu2, e⟩ := hRB.2.2.2.2.2.2.2.2 y
  obtain ⟨w, hw, hwu⟩ := hR.2.2.2.2.1
  obtain ⟨g, hg, hgu⟩ := hR.2.2.2.2.2.1
  have hM := (_root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB φ Q QB hbc).2.1 (n, 0)
  set f := (w * algebraMap A K g) ^ n * Ring.inverse (C.chartGenerator i) ^ n with hf
  have hfu : IsUnit f := ((hwu.mul hgu).pow n).mul (hu.ringInverse.pow n)
  have key : ∀ z ∈ 𝔈B ^ n, z * φ f ∈ Algebra.adjoin B (φ '' (C.chartAlgebra i : Set K)) := by
    intro z hz
    have hz' : z ∈ Submodule.span B (φ '' (Q.piece (n, 0) : Set K)) := hM ▸ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_reesComponent_of_mem_pow hRB.2.2.1 hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, hm, rfl⟩ := hz
      rw [← map_mul]
      refine Algebra.subset_adjoin ⟨m * f, ?_, rfl⟩
      have hmn : m * (w * algebraMap A K g) ^ n ∈ Q.piece (n, n) := by
        have h := Q.mul_mem_piece (n, 0) (0, n) _ _ hm (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_algebraMap_pow_mem_reesComponent hR.2.2.1 hw hg n)
        have e' : ((n, 0) + (0, n) : ℕ × ℕ) = (n, n) := by simp
        exact e' ▸ h
      rw [hf, ← mul_assoc]
      exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mul_inverse_pow_mem_firstChart_of_mem_reesComponent hR.2.2.1 C hcc i n hmn
    | zero => rw [zero_mul]; exact zero_mem _
    | add z z' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul b z _ h => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ h b
  exact ⟨x₁ * φ f, key _ h₁, x₂ * φ f, key _ h₂, hu2.mul (hfu.map φ), by rw [← e]; ring⟩

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.ReesFractions
