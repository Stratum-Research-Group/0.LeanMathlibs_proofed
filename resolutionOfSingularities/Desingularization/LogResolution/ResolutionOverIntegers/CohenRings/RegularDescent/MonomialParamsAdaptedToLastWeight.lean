import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LastWeightDivisibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_monomial_params_adapted_to_last_weight (hb : ChartAxioms Λ) {j : ℕ} {G : TorusGrading Λ K (j + 1)} {A' x : Subalgebra Λ K} (hA'x : A' ≤ x)
    (hxl : IsLocalSubalgebra x) (hU : HasUnitOfEachUnitWeight G A' x) {nr D : ℕ} (xp : Fin nr → K) (hN : HomogeneousNonUnitsMemSpan G A' x xp) (hI : IsIntegralResidueField x)
    (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) {d : ℕ} (hd : 0 < d)
    (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : K), a ∈ A' → a ∈ G.pc l → IsUnitIn x a → (d : ℤ) ∣ l (Fin.last j))
    (tA : Fin (nr + D) → A') (wt : Fin (nr + D) → Fin (j + 1) → ℤ)
    (htx : ∀ k, ((tA (Fin.castAdd D k) : A') : K) = xp k) (hxpx : ∀ k, xp k ∈ nonUnitsIn x) (iν : Fin D) (ν : A'ˣ)
    (hνt : (ν : A') = tA (Fin.natAdd nr iν)) (hνi : (((ν⁻¹ : A'ˣ) : A') : K) = (((ν : A') : K))⁻¹)
    (hνw : ((ν : A') : K) ∈ G.pc (wt (Fin.natAdd nr iν))) (hνd : wt (Fin.natAdd nr iν) (Fin.last j) = d)
    (hlast : ∀ k, k ≠ iν → wt (Fin.natAdd nr k) (Fin.last j) = 0) (xs : Finset (Fin (nr + D)))
    (hxs : ∀ i ∈ xs, (i : ℕ) < nr) :
    ∃ (iν' : Fin (nr + D)) (Io : Finset (Fin (nr + D))),
      iν' ∉ Io ∧ xs ⊆ Io ∧ (∀ i ∈ Io, ((tA i : A') : K) ∈ nonUnitsIn x) ∧
      ∃ ν : A'ˣ, (ν : A') = tA iν' ∧ 1 ≤ wt iν' (Fin.last j) ∧
      (∀ i, i ∉ Io → i ≠ iν' → wt i (Fin.last j) = 0) ∧
      (∀ (l : Fin (j + 1) → ℤ) (a : A'), (a : K) ∈ G.pc l → ∃ (k : ℤ) (l₀ : Fin (j + 1) → ℤ) (c₀ : A'),
        l₀ (Fin.last j) = 0 ∧ (c₀ : K) ∈ G.pc l₀ ∧
        a - c₀ * ((ν ^ k : A'ˣ) : A') ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin (nr + D))))) ∧
      ∀ (l : Fin (j + 1) → ℤ) (a : A'), l (Fin.last j) = 0 → (a : K) ∈ G.pc l →
        a ∉ Ideal.span ((fun i => tA i) '' (Io : Set (Fin (nr + D)))) →
        ∃ b : A', a * b - 1 ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin (nr + D)))) := by
  classical
  set Io : Finset (Fin (nr + D)) := Finset.univ.filter (fun i => (i : ℕ) < nr) with hIo
  have hcast : ∀ (i : Fin (nr + D)) (h : (i : ℕ) < nr), i = Fin.castAdd D ⟨i, h⟩ := fun i h => Fin.ext rfl
  have hset : Subtype.val '' ((fun i => tA i) '' (Io : Set (Fin (nr + D)))) = Set.range xp := by
    ext z; constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have hi' : (i : ℕ) < nr := (Finset.mem_filter.1 hi).2
      refine ⟨⟨i, hi'⟩, ?_⟩
      rw [← htx, ← hcast i hi']
    · rintro ⟨k, rfl⟩
      refine ⟨tA (Fin.castAdd D k), ⟨Fin.castAdd D k, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, rfl⟩, htx k⟩
  have hspan : ∀ z : A', z ∈ Ideal.span ((fun i => tA i) '' (Io : Set (Fin (nr + D)))) ↔
      (z : K) ∈ spanIn A' (Set.range xp) := by
    intro z; rw [mem_ideal_span_iff_mem_spanIn, hset]
  have hνK : ((ν : A') : K) ≠ 0 := by
    intro h0
    have := congrArg (fun z : A' => (z : K)) ν.mul_inv
    simp only [Subalgebra.coe_mul, h0, zero_mul, OneMemClass.coe_one] at this
    exact zero_ne_one this
  have hzp : ∀ k : ℤ, (((ν ^ k : A'ˣ) : A') : K) = ((ν : A') : K) ^ k := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simp only [zpow_natCast, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
    · simp only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hνi]
  refine ⟨Fin.natAdd nr iν, Io, by simp [hIo], fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hxs i hi⟩,
    fun i hi => ?_, ν, hνt, by rw [hνd]; exact_mod_cast hd, fun i hi hiν => ?_, fun l a hal => ?_,
    fun l a hl hal ha => ?_⟩
  · have hi' : (i : ℕ) < nr := (Finset.mem_filter.1 hi).2
    rw [hcast i hi', htx]; exact hxpx _
  · refine Fin.addCases (fun k hk hk' => ?_) (fun k hk hk' => ?_) i hi hiν
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩) hk
    · exact hlast k (fun h => hk' (by rw [h]))
  · have hνC : ((ν : A') : K) ∈ A' := (ν : A').2
    have hνiC : ((ν : A') : K)⁻¹ ∈ A' := by rw [← hνi]; exact ((ν⁻¹ : A'ˣ) : A').2
    obtain ⟨k, l₀, c₀, hc₀, hl₀, hc₀w, hmem⟩ := exists_sub_mul_zpow_mem_spanIn hd hdiv hN hνC hνiC hνK hνw hνd l a a.2 hal
    refine ⟨k, l₀, ⟨c₀, hc₀⟩, hl₀, hc₀w, (hspan _).2 ?_⟩
    push_cast
    rw [hzp]; exact hmem
  · have hJ : (a : K) ∉ spanIn A' (Set.range xp) := fun h => ha ((hspan a).2 h)
    obtain ⟨b, hb', hmem⟩ := exists_mul_sub_one_mem_spanIn_of_not_mem hb hA'x hxl hU hN hI hmΛ l a a.2 hal hJ
    refine ⟨⟨b, hb'⟩, (hspan _).2 ?_⟩
    push_cast; exact hmem
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
