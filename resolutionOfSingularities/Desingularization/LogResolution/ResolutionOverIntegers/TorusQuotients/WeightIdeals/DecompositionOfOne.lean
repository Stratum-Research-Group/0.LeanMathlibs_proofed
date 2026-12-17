import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedMaximalIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open DirectSum SetLike

section
variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ) [GradedRing 𝒜]

theorem decompose_one_of_ne_zero {l : ℤ} (hl : l ≠ 0) : (decompose 𝒜 (1 : A) l : A) = 0 :=
  decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (Ne.symm hl)

theorem one_not_mem_sup_span_sub_one {mm : Ideal A} (hmh : mm.IsHomogeneous 𝒜) (hmt : mm ≠ ⊤) {w : ℤ} (hw : 0 < w)
    {ν ν' : A} (hν : ν ∈ 𝒜 w) (hνν : ν * ν' - 1 ∈ mm) : (1 : A) ∉ mm ⊔ Ideal.span {ν - 1} := by
  classical
  intro h1
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  set gl : ℤ → A := fun l => (decompose 𝒜 c l : A) with hgl
  have hcomp : ∀ l : ℤ, (decompose 𝒜 (1 : A) l : A) =
      (decompose 𝒜 m l : A) + (gl (l - w) * ν - gl l) := by
    intro l
    have e := congrArg (fun z => (decompose 𝒜 z l : A)) hmy
    simp only at e
    rw [← e, mul_sub, mul_one, decompose_add, decompose_sub, DirectSum.add_apply, DirectSum.sub_apply,
      AddMemClass.coe_add, AddSubgroupClass.coe_sub]
    have el : l = (l - w) + w := by ring
    conv_lhs => rw [el]
    rw [coe_decompose_mul_add_of_right_mem 𝒜 hν, ← el]
  have hstep : ∀ l : ℤ, l ≠ 0 → gl (l - w) * ν - gl l ∈ mm := by
    intro l hl
    have := hcomp l
    rw [decompose_one_of_ne_zero 𝒜 hl] at this
    have e : gl (l - w) * ν - gl l = -(decompose 𝒜 m l : A) := by
      linear_combination -this
    rw [e]; exact mm.neg_mem (hmh l hm)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ l : ℤ, N ≤ l.natAbs → gl l = 0 := by
    refine ⟨(decompose 𝒜 c).support.sup (fun l => l.natAbs) + 1, fun l hl => ?_⟩
    have : l ∉ (decompose 𝒜 c).support := by
      intro hmem
      have := Finset.le_sup (f := fun l : ℤ => l.natAbs) hmem
      simp only at this
      omega
    rw [DFinsupp.notMem_support_iff] at this
    simp [hgl, this]
  have hneg : ∀ k : ℕ, ∀ l : ℤ, l < 0 → l + N ≤ k → gl l ∈ mm := by
    intro k
    induction k with
    | zero =>
      intro l hl hk
      rw [hN l (by omega)]; exact mm.zero_mem
    | succ k ih =>
      intro l hl hk
      by_cases hb : l + N ≤ 0
      · rw [hN l (by omega)]; exact mm.zero_mem
      · have h2 := ih (l - w) (by omega) (by push_cast at hk; omega)
        have := hstep l (by omega)
        have e : gl l = gl (l - w) * ν - (gl (l - w) * ν - gl l) := by ring
        rw [e]; exact mm.sub_mem (mm.mul_mem_right _ h2) this
  have hpos : ∀ k : ℕ, ∀ l : ℤ, 0 ≤ l → (N : ℤ) - l ≤ k → gl l ∈ mm := by
    intro k
    induction k with
    | zero =>
      intro l hl hk
      rw [hN l (by omega)]; exact mm.zero_mem
    | succ k ih =>
      intro l hl hk
      by_cases hb : (N : ℤ) - l ≤ 0
      · rw [hN l (by omega)]; exact mm.zero_mem
      · have h2 := ih (l + w) (by omega) (by push_cast at hk; omega)
        have := hstep (l + w) (by omega)
        rw [show l + w - w = l by ring] at this
        have e : gl l = -((ν * ν' - 1) * gl l) + ν' * (gl l * ν - gl (l + w)) + ν' * gl (l + w) := by ring
        rw [e]
        exact mm.add_mem (mm.add_mem (mm.neg_mem (mm.mul_mem_right _ hνν)) (mm.mul_mem_left _ this))
          (mm.mul_mem_left _ h2)
  have h0 := hcomp 0
  rw [decompose_one_zero] at h0
  have ha := hneg (N : ℕ) (0 - w) (by omega) (by omega)
  have hb := hpos (N : ℕ) 0 le_rfl (by omega)
  apply hmt
  rw [Ideal.eq_top_iff_one, h0]
  exact mm.add_mem (hmh 0 hm) (mm.sub_mem (mm.mul_mem_right _ ha) hb)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
