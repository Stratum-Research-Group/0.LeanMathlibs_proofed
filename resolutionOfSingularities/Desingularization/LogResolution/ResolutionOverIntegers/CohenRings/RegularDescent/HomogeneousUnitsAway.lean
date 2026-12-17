import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAtMaximalIdeal
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

theorem exists_mem_minimalPrimes_of_map_eq_monomial {A Rl : Type*} [CommRing A] [CommRing Rl] [IsLocalRing Rl] [IsNoetherianRing Rl] [Algebra A Rl] (qs : Ideal A)
    [hqs : qs.IsPrime] [IsLocalization.AtPrime Rl qs] {nr : ℕ} (X : Fin nr → A) (α : Fin nr → ℕ)
    (hmax : Ideal.span (Set.range fun i => algebraMap A Rl (X i)) = maximalIdeal Rl) (hdim : ringKrullDim Rl = nr)
    (I0 : Ideal A) (hI : I0.map (algebraMap A Rl) = Ideal.span {algebraMap A Rl (∏ i, X i ^ α i)})
    (i : Fin nr) (hi : α i ≠ 0) : ∃ P ∈ I0.minimalPrimes, P ≤ qs ∧ X i ∈ P := by
  classical
  obtain ⟨hreg, hx, hli⟩ := isRegularLocalRing_of_span_eq_maximalIdeal (fun i => algebraMap A Rl (X i)) hmax hdim
  have hne : ∀ k, (maximalIdeal Rl).toCotangent ⟨_, hx k⟩ ≠ 0 := fun k => hli.ne_zero k
  haveI hPi : (Ideal.span {algebraMap A Rl (X i)}).IsPrime := isPrime_span_singleton_of_toCotangent_ne_zero _ (hx i) (hne i)
  set Pi := (Ideal.span {algebraMap A Rl (X i)}).comap (algebraMap A Rl) with hPidef
  haveI : Pi.IsPrime := Ideal.comap_isPrime _ _
  have hmon : algebraMap A Rl (∏ k, X k ^ α k) ∈ Ideal.span {algebraMap A Rl (X i)} := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
      (Nat.pos_of_ne_zero hi))
  have hIP : I0 ≤ Pi := by
    rw [hPidef, ← Ideal.map_le_iff_le_comap, hI, Ideal.span_le, Set.singleton_subset_iff]
    exact hmon
  obtain ⟨P, hP, hPLe⟩ := Ideal.exists_minimalPrimes_le hIP
  haveI hPp : P.IsPrime := hP.1.1
  have hPiq : Pi ≤ qs := by
    intro a ha
    have h1 : algebraMap A Rl a ∈ maximalIdeal Rl := by
      have := Ideal.span_singleton_le_iff_mem _ |>.2 (hx i)
      exact this ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rl qs a).1 h1
  have hPq : P ≤ qs := hPLe.trans hPiq
  refine ⟨P, hP, hPq, ?_⟩
  have hdisj : Disjoint (qs.primeCompl : Set A) P := by
    rw [Set.disjoint_left]; intro a ha haP; exact ha (hPq haP)
  haveI hPm : (P.map (algebraMap A Rl)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ Rl P hPp hdisj
  have hmonP : algebraMap A Rl (∏ k, X k ^ α k) ∈ P.map (algebraMap A Rl) := by
    have : I0.map (algebraMap A Rl) ≤ P.map (algebraMap A Rl) := Ideal.map_mono hP.1.2
    exact this (by rw [hI]; exact Ideal.mem_span_singleton_self _)
  rw [map_prod] at hmonP
  obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.1 hmonP
  rw [map_pow] at hl
  have hl' := hPm.mem_of_pow_mem _ hl
  have hlP : algebraMap A Rl (X l) ∈ Ideal.span {algebraMap A Rl (X i)} := by
    have hle : P.map (algebraMap A Rl) ≤ Ideal.span {algebraMap A Rl (X i)} := by
      rw [Ideal.map_le_iff_le_comap]; exact hPLe
    exact hle hl'
  have hli' : l = i := by
    by_contra hil
    exact not_mem_span_singleton_of_linearIndependent_cotangent _ hx hli hil hlP
  rw [hli'] at hl'
  have := IsLocalization.under_map_of_isPrime_disjoint qs.primeCompl Rl hPp hdisj
  rw [← this]
  exact hl'

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isUnitIn_iff_of_away {n : ℕ} {G : TorusGrading Λ K n} {B x y : Subalgebra Λ K}
    (hiso : ∀ (l : Fin n → ℤ) (a : K), a ∈ B → a ∈ G.pc l → (IsUnitIn y a ↔ IsUnitIn x a)) {h : K} (hhB : h ∈ B)
    (hh : IsHomogeneous G h) (hhx : IsUnitIn x h) (hhy : IsUnitIn y h) (hx : away B h ≤ x) (hy : away B h ≤ y) :
    ∀ (l : Fin n → ℤ) (a : K), a ∈ away B h → a ∈ G.pc l → (IsUnitIn y a ↔ IsUnitIn x a) := by
  intro l a ha hal
  have h0 : h ≠ 0 := hhx.2.1
  obtain ⟨k, hk⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hhB h0).1 ha
  obtain ⟨wh, hwh⟩ := hh
  have key := hiso _ _ hk (G.mul _ _ _ _ (pow_mem_piece G hwh k) hal)
  have hhk : h ^ k ∈ away B h := (away B h).pow_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B h hhB) k
  constructor
  · intro hu
    have h1 := key.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hhy k) hu)
    rw [mul_comm] at h1
    exact isUnitIn_left_of_mul h1 (hx ha) (hx hhk)
  · intro hu
    have h1 := key.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hhx k) hu)
    rw [mul_comm] at h1
    exact isUnitIn_left_of_mul h1 (hy ha) (hy hhk)

theorem exists_isHomogeneous_unit_subset_away (hg : GradingProperties Λ) {n : ℕ} (G : TorusGrading Λ K n) {B x : Subalgebra Λ K} (hBi : G.IsHomogeneous B)
    (hxB : x ∈ spec B) (T : Finset K) (hT : ∀ f ∈ T, f ∈ x ∧ IsHomogeneous G f) :
    ∃ H ∈ B, IsHomogeneous G H ∧ IsUnitIn x H ∧ ∀ f ∈ T, f ∈ away B H := by
  classical
  have hden : ∀ f ∈ T, ∃ h ∈ B, IsHomogeneous G h ∧ IsUnitIn x h ∧ h * f ∈ B := fun f hf =>
    exists_homogeneous_denominator hg hBi hxB (hT f hf).1 (hT f hf).2
  choose! hf hfB hfh hfx hff using hden
  set H : K := ∏ f ∈ T, hf f with hH
  have hHB : H ∈ B := B.prod_mem fun f hfT => hfB f hfT
  have hHh : IsHomogeneous G H := Finset.prod_induction _ (IsHomogeneous G) (fun a c ha hc => isHomogeneous_mul ha hc) ⟨0, G.one⟩
    (fun f hfT => hfh f hfT)
  have hHx : IsUnitIn x H := Finset.prod_induction _ (IsUnitIn x) (fun a c ha hc => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul ha hc)
    ⟨x.one_mem, one_ne_zero, by rw [inv_one]; exact x.one_mem⟩ (fun f hfT => hfx f hfT)
  refine ⟨H, hHB, hHh, hHx, fun f hfT => ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hHB hHx.2.1]
  refine ⟨1, ?_⟩
  rw [pow_one, hH, ← Finset.prod_erase_mul _ _ hfT, mul_assoc]
  exact B.mul_mem (B.prod_mem fun g hg => hfB g (Finset.mem_of_mem_erase hg)) (hff f hfT)

theorem algebraMap_mem_piece_zero {n : ℕ} (G : TorusGrading Λ K n) (c : Λ) : algebraMap Λ K c ∈ G.pc 0 := by
  have := Submodule.smul_mem (G.pc 0) c G.one
  rwa [Algebra.smul_def, mul_one] at this

end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
