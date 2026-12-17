import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialLatticeIndexDecrease
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}

theorem exists_stratum_index_eq_maxMultiplicity_ne_top (hI : IdealSheafProperties k) (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V)
    (hSimp : ∀ R ∈ V, IsSimplicial V (pullback X π₀) R) (hns : ∃ R ∈ V, ¬ IsSimpleNormalCrossingsAt (pullback X π₀) R) :
    ∃ R₀ ∈ strata V (pullback X π₀), (monomialLattice V (pullback X π₀) R₀).index = maxMultiplicity V (pullback X π₀) ∧
      monomialLattice V (pullback X π₀) R₀ ≠ ⊤ := by
  obtain ⟨R, hR, hns⟩ := hns
  obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_stratum_le_components_eq_index_dvd hL hI hG hR
  obtain ⟨R₀, hR₀, he⟩ := exists_index_monomialLattice_eq_maxMultiplicity hL hG ⟨ηR, hηR⟩
  refine ⟨R₀, hR₀, he, fun htop => hns ?_⟩
  rw [← AddSubgroup.index_eq_one] at htop
  have h1 : (monomialLattice V (pullback X π₀) ηR).index ≤ 1 := by rw [← htop, he]; exact index_monomialLattice_le_maxMultiplicity hL hG hηR
  have h0 : (monomialLattice V (pullback X π₀) ηR).index ≠ 0 := AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1)
  have h2 : (monomialLattice V (pullback X π₀) ηR).index = 1 := by omega
  rw [h2, Nat.dvd_one, AddSubgroup.index_eq_one] at hdvd
  exact (hL.snc K X π₀ V hG R hR).2 hdvd

theorem exists_monomials_of_mem_monomialLattice (hI : IdealSheafProperties k) (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∀ l ∈ monomialLattice V (pullback X π₀) R, ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R,
      ∀ ξ : components V (pullback X π₀) R, l ξ = ord (pullback X π₀) ξ.1 m₁ - ord (pullback X π₀) ξ.1 m₂ := by
  have h1 := one_mem_monomials hI hG hR
  have hord1 : ∀ ξ : components V (pullback X π₀) R, ord (pullback X π₀) ξ.1 1 = 0 := fun ξ =>
    ord_one hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_of_le hI hG hR ξ.2.1 ξ.2.2.1 h1)
  have hmul : ∀ a ∈ monomials (pullback X π₀) R, ∀ b ∈ monomials (pullback X π₀) R, ∀ ξ : components V (pullback X π₀) R,
      ord (pullback X π₀) ξ.1 (a * b) = ord (pullback X π₀) ξ.1 a + ord (pullback X π₀) ξ.1 b := fun a ha b hb ξ =>
    ord_mul hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_of_le hI hG hR ξ.2.1 ξ.2.2.1 ha)
      (mem_monomials_of_le hI hG hR ξ.2.1 ξ.2.2.1 hb)
  intro l hl
  induction hl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨m, hm, 1, h1, fun ξ => by simp [tropicalization, hord1 ξ]⟩
  | zero => exact ⟨1, h1, 1, h1, fun ξ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, ha₁, a₂, ha₂, ea⟩ := hx
    obtain ⟨b₁, hb₁, b₂, hb₂, eb⟩ := hy
    refine ⟨a₁ * b₁, mul_mem_monomials ha₁ hb₁, a₂ * b₂, mul_mem_monomials ha₂ hb₂, fun ξ => ?_⟩
    rw [Pi.add_apply, ea ξ, eb ξ, hmul _ ha₁ _ hb₁, hmul _ ha₂ _ hb₂]; ring
  | neg x _ hx =>
    obtain ⟨a₁, ha₁, a₂, ha₂, ea⟩ := hx
    exact ⟨a₂, ha₂, a₁, ha₁, fun ξ => by rw [Pi.neg_apply, ea ξ]; ring⟩

theorem exists_stratum_weights_of_monomialLattice_ne_top (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hE : ExistsNonzeroDualPointInUnitBox) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V)
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hS₀ : IsSimplicial V (pullback X π₀) R₀) (hne : monomialLattice V (pullback X π₀) R₀ ≠ ⊤) :
    ∃ η ∈ V, R₀ ≤ η ∧ IsStratum (pullback X π₀) η ∧ ∃ w : components V (pullback X π₀) η → ℚ, (∀ ξ, 0 < w ξ) ∧
      (∀ ξ, w ξ < 1) ∧ (∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z) ∧
      2 ≤ (components V (pullback X π₀) η).ncard := by
  classical
  letI : Fintype (components V (pullback X π₀) R₀) := (hL.fin K X π₀ V hG R₀ hR₀).fintype
  obtain ⟨w, hwd, hw0, hwb⟩ := exists_integral_weight_mem_unitBox hE (monomialLattice V (pullback X π₀) R₀) hS₀ hne
  obtain ⟨l, hl, hl0, hlT⟩ := exists_mem_nonneg_eq_zero_iff_mem (monomialLattice V (pullback X π₀) R₀) hS₀ {j | w j ≠ 0}
  obtain ⟨m₁, h₁, m₂, h₂, hl12⟩ := exists_monomials_of_mem_monomialLattice hI hL hG hR₀ l hl
  have hdiv : m₁ / m₂ ∈ R₀ := by
    rw [hL.div K X π₀ V hG R₀ hR₀ m₂ h₂ m₁ h₁]
    intro ξ hξ
    have := hl0 ⟨ξ, hξ⟩; rw [hl12] at this; simp only at this; omega
  have hm := div_mem_monomials h₁ h₂ hdiv
  have hordm : ∀ ξ : components V (pullback X π₀) R₀, ord (pullback X π₀) ξ.1 (m₁ / m₂) = l ξ := fun ξ => by
    rw [hl12, ord_div hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_of_le hI hG hR₀ ξ.2.1 ξ.2.2.1 h₁)
      (mem_monomials_of_le hI hG hR₀ ξ.2.1 ξ.2.2.1 h₂)]
  obtain ⟨η, hη, hR₀η, hst, -, hc⟩ := hL.face K X π₀ V hG R₀ hR₀ _ hm
  have hsub : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R₀ := fun ξ h => ⟨h.1, hR₀η.trans h.2.1, h.2.2⟩
  have hmemη : ∀ j : components V (pullback X π₀) R₀, j.1 ∈ components V (pullback X π₀) η ↔ w j ≠ 0 := by
    intro j
    constructor
    · intro h
      have := (hc j.1 j.2).1 h.2.1
      rw [hordm j] at this
      exact (hlT j).1 this
    · intro h
      refine ⟨j.2.1, (hc j.1 j.2).2 ?_, j.2.2.2⟩
      rw [hordm j]; exact (hlT j).2 h
  let w' : components V (pullback X π₀) η → ℚ := fun ξ => w ⟨ξ.1, hsub ξ.2⟩
  have hext : ∀ j, extendWeightsByZero (W := V) (R := R₀) w' j = w j := by
    intro j
    unfold extendWeightsByZero
    split_ifs with h
    · rfl
    · by_contra hne'; exact h ((hmemη j).2 (Ne.symm hne'))
  refine ⟨η, hη, hR₀η, hst, w', fun ξ => ?_, fun ξ => (hwb _).2, ?_, ?_⟩
  · have h1 := (hwb ⟨ξ.1, hsub ξ.2⟩).1
    have h2 : w ⟨ξ.1, hsub ξ.2⟩ ≠ 0 := (hmemη ⟨ξ.1, hsub ξ.2⟩).1 ξ.2
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro m' hm'
    obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K X π₀ V hG R₀ hR₀ η hη hR₀η).2 m' hm'
    have e1 : weightedOrder V (pullback X π₀) η w' m' = weightedOrder V (pullback X π₀) η w' m₀ := by
      unfold weightedOrder
      apply finsum_congr; intro ξ
      rw [ord_eq_of_isUnitIn_div hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 hm₀.2.1 (isUnitIn_of_le ξ.2.2.1 hu)]
    rw [e1, weightedOrder_eq_sum_extendWeightsByZero (W := V) (R := R₀) hsub]
    obtain ⟨z, hz⟩ := hwd _ (AddSubgroup.subset_closure ⟨m₀, hm₀, rfl⟩)
    refine ⟨z, ?_⟩
    rw [← hz]
    apply Finset.sum_congr rfl; intro j _; rw [hext j]; rfl
  · have hfin : (components V (pullback X π₀) η).Finite := hL.fin K X π₀ V hG η hη
    rw [Nat.succ_le_iff, Set.one_lt_ncard_iff hfin]
    obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    by_cases hall : ∀ j, w j ≠ 0 → j = j₀
    · exfalso
      obtain ⟨l', hl', hl'1⟩ := hL.prim K X π₀ V hG R₀ hR₀ j₀
      obtain ⟨z, hz⟩ := hwd l' hl'
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by
        have : w j = 0 := by by_contra h; exact hj (hall j h)
        rw [this, zero_mul]) (by simp), hl'1] at hz
      simp only [Int.cast_one, mul_one] at hz
      have a1 : (0 : ℚ) < z := hz ▸ lt_of_le_of_ne (hwb j₀).1 (Ne.symm hj₀)
      have a2 : (z : ℚ) < 1 := hz ▸ (hwb j₀).2
      have b1 : 0 < z := by exact_mod_cast a1
      have b2 : z < 1 := by exact_mod_cast a2
      omega
    · push Not at hall
      obtain ⟨j₁, hj₁, hne₁⟩ := hall
      exact ⟨j₀.1, j₁.1, (hmemη j₀).2 hj₀, (hmemη j₁).2 hj₁, fun h => hne₁ (Subtype.ext h.symm)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
