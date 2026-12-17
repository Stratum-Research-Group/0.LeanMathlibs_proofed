import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ShrunkMonomialChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem zpow_mem_and_inv_mem_and_mem_piece {n : ℕ} {G : TorusGrading Λ K n} {C : Subalgebra Λ K} {ν : K} {wν : Fin n → ℤ} (hνC : ν ∈ C)
    (hνi : ν⁻¹ ∈ C) (hνw : ν ∈ G.pc wν) (k : ℤ) : ν ^ k ∈ C ∧ (ν ^ k)⁻¹ ∈ C ∧ ν ^ k ∈ G.pc (k • wν) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp only [zpow_natCast, natCast_zsmul]
    exact ⟨C.pow_mem hνC m, by rw [← inv_pow]; exact C.pow_mem hνi m, pow_mem_piece G hνw m⟩
  · simp only [zpow_neg, zpow_natCast, inv_inv, neg_smul, natCast_zsmul]
    exact ⟨by rw [← inv_pow]; exact C.pow_mem hνi m, C.pow_mem hνC m, G.inv _ _ (pow_mem_piece G hνw m)⟩

theorem dvd_last_weight_of_away {j : ℕ} {G : TorusGrading Λ K (j + 1)} {C x : Subalgebra Λ K} {d : ℤ}
    (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : K), a ∈ C → a ∈ G.pc l → IsUnitIn x a → d ∣ l (Fin.last j)) {h : K}
    (hhC : h ∈ C) (hh : IsHomogeneous G h) (hhx : IsUnitIn x h) :
    ∀ (l : Fin (j + 1) → ℤ) (a : K), a ∈ away C h → a ∈ G.pc l → IsUnitIn x a → d ∣ l (Fin.last j) := by
  intro l a ha hal hax
  obtain ⟨k, hk⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hhC hhx.2.1).1 ha
  obtain ⟨wh, hwh⟩ := hh
  have h1 := hdiv _ _ hk (G.mul _ _ _ _ (pow_mem_piece G hwh k) hal)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_pow hhx k) hax)
  have h2 := hdiv _ _ hhC hwh hhx
  simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at h1
  have := dvd_sub h1 (dvd_mul_of_dvd_right h2 (k : ℤ))
  simpa using this

theorem exists_sub_mul_zpow_mem_spanIn {j : ℕ} {G : TorusGrading Λ K (j + 1)} {C x : Subalgebra Λ K} {r : ℕ} {xp : Fin r → K} {d : ℕ}
    (hd : 0 < d) (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : K), a ∈ C → a ∈ G.pc l → IsUnitIn x a → (d : ℤ) ∣ l (Fin.last j))
    (hN : HomogeneousNonUnitsMemSpan G C x xp) {ν : K} {wν : Fin (j + 1) → ℤ} (hνC : ν ∈ C) (hνi : ν⁻¹ ∈ C) (hν0 : ν ≠ 0)
    (hνw : ν ∈ G.pc wν) (hνd : wν (Fin.last j) = d) (l : Fin (j + 1) → ℤ) (a : K) (ha : a ∈ C) (hal : a ∈ G.pc l) :
    ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : K), c₀ ∈ C ∧ l₀ (Fin.last j) = 0 ∧ c₀ ∈ G.pc l₀ ∧
      a - c₀ * ν ^ k ∈ spanIn C (Set.range xp) := by
  by_cases hax : IsUnitIn x a
  · obtain ⟨k, hk⟩ := hdiv l a ha hal hax
    obtain ⟨h1, -, h3⟩ := zpow_mem_and_inv_mem_and_mem_piece hνC hνi hνw (-k)
    refine ⟨k, l + (-k) • wν, a * ν ^ (-k), C.mul_mem ha h1, ?_, G.mul _ _ _ _ hal h3, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hνd, hk]; ring
    · have e : a - a * ν ^ (-k) * ν ^ k = 0 := by
        rw [mul_assoc, ← zpow_add₀ hν0, neg_add_cancel, zpow_zero, mul_one, sub_self]
      rw [e]; exact Submodule.zero_mem _
  · refine ⟨0, 0, 0, C.zero_mem, rfl, Submodule.zero_mem _, ?_⟩
    rw [zero_mul, sub_zero]
    exact hN l a ha hal hax

theorem exists_mul_sub_one_mem_spanIn_of_not_mem [IsLocalRing Λ] (hb : ChartAxioms Λ) {j : ℕ} {G : TorusGrading Λ K (j + 1)} {C x : Subalgebra Λ K} {r : ℕ}
    {xp : Fin r → K} (hCx : C ≤ x) (hxl : IsLocalSubalgebra x) (hU : HasUnitOfEachUnitWeight G C x) (hN : HomogeneousNonUnitsMemSpan G C x xp) (hI : IsIntegralResidueField x)
    (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) (l : Fin (j + 1) → ℤ) (a : K) (ha : a ∈ C)
    (hal : a ∈ G.pc l) (hJ : a ∉ spanIn C (Set.range xp)) :
    ∃ b ∈ C, a * b - 1 ∈ spanIn C (Set.range xp) := by
  have hax : IsUnitIn x a := by
    by_contra h; exact hJ (hN l a ha hal h)
  obtain ⟨z, hzC, hzl, hz0, hziC⟩ := hU l a ha hal hax
  set a0 := a * z⁻¹ with ha0
  have ha0C : a0 ∈ C := C.mul_mem ha hziC
  have ha0w : a0 ∈ G.pc 0 := by
    have := G.mul _ _ _ _ hal (G.inv _ _ hzl); rwa [add_neg_cancel] at this
  have ha0x : IsUnitIn x a0 :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul hax ⟨hCx hziC, inv_ne_zero hz0, by rw [inv_inv]; exact hCx hzC⟩
  obtain ⟨n, c, hn⟩ := hI a0 (hCx ha0C)
  obtain ⟨m, c', c0, hc0, hE⟩ := exists_mul_add_unit_mem_nonUnitsIn hb hxl hmΛ (hCx ha0C) ha0x n c hn
  set Q := a0 ^ m + ∑ i ∈ Finset.range m, algebraMap Λ K (c' i) * a0 ^ i with hQ
  have hQC : Q ∈ C := pow_add_sum_mul_pow_mem ha0C m c'
  have hQw : Q ∈ G.pc 0 := by
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · have := pow_mem_piece G ha0w m; rwa [smul_zero] at this
    · have := G.mul _ _ _ _ (algebraMap_mem_piece_zero G (c' i)) (pow_mem_piece G ha0w i)
      rwa [smul_zero, add_zero] at this
  set E := a0 * Q + algebraMap Λ K c0 with hEdef
  have hEC : E ∈ C := C.add_mem (C.mul_mem ha0C hQC) (C.algebraMap_mem c0)
  have hEw : E ∈ G.pc 0 := by
    refine Submodule.add_mem _ ?_ (algebraMap_mem_piece_zero G c0)
    have := G.mul _ _ _ _ ha0w hQw; rwa [add_zero] at this
  have hEJ : E ∈ spanIn C (Set.range xp) := hN 0 E hEC hEw hE.2
  obtain ⟨u, rfl⟩ := hc0
  set ci : K := algebraMap Λ K ((u⁻¹ : Λˣ) : Λ) with hci
  have hciC : ci ∈ C := C.algebraMap_mem _
  have hcc : algebraMap Λ K (u : Λ) * ci = 1 := by rw [hci, ← map_mul, Units.mul_inv, map_one]
  refine ⟨z⁻¹ * Q * (-ci), C.mul_mem (C.mul_mem hziC hQC) (C.neg_mem hciC), ?_⟩
  have e : a * (z⁻¹ * Q * (-ci)) - 1 = (-ci) * E := by
    rw [hEdef, ha0]
    have : (-ci) * (a * z⁻¹ * Q + algebraMap Λ K (u : Λ)) =
        -(ci * (a * z⁻¹ * Q)) - ci * algebraMap Λ K (u : Λ) := by ring
    rw [this, mul_comm ci (algebraMap Λ K (u : Λ)), hcc]; ring
  rw [e]
  exact Submodule.smul_mem (Submodule.span C (Set.range xp)) (⟨-ci, C.neg_mem hciC⟩ : C) hEJ
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
