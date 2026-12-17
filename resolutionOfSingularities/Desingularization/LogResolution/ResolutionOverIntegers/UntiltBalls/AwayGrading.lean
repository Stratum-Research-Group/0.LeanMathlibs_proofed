import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ImageGrading

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open DirectSum

section
variable {ι T σ : Type*} [DecidableEq ι] [AddCommGroup ι] [CommRing T] [SetLike σ T]
  [AddSubgroupClass σ T] (𝒜 : ι → σ) [GradedRing 𝒜]

def awayGrading {s : T} {d : ι} (hs : s ∈ 𝒜 d) (l : ι) : AddSubgroup (Localization.Away s) where
  carrier := {x | ∃ (n : ℕ) (a : T), a ∈ 𝒜 (l + n • d) ∧
    x * algebraMap T (Localization.Away s) (s ^ n) = algebraMap T (Localization.Away s) a}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, ha, hxa⟩ ⟨m, b, hb, hyb⟩
    refine ⟨n + m, a * s ^ m + b * s ^ n, ?_, ?_⟩
    · refine add_mem ?_ ?_
      · have := SetLike.GradedMul.mul_mem ha (SetLike.pow_mem_graded m hs)
        convert this using 2; rw [add_smul]; abel
      · have := SetLike.GradedMul.mul_mem hb (SetLike.pow_mem_graded n hs)
        convert this using 2; rw [add_smul]; abel
    · rw [map_add, map_mul, map_mul, ← hxa, ← hyb, pow_add, map_mul]
      simp only [map_pow]; ring
  neg_mem' := by
    rintro x ⟨n, a, ha, hxa⟩
    exact ⟨n, -a, neg_mem ha, by rw [map_neg, ← hxa]; ring⟩

variable {𝒜} {s : T} {d : ι} (hs : s ∈ 𝒜 d)

theorem mem_awayGrading_iff {l : ι} {x : Localization.Away s} :
    x ∈ awayGrading 𝒜 hs l ↔ ∃ (n : ℕ) (a : T), a ∈ 𝒜 (l + n • d) ∧
      x * algebraMap T (Localization.Away s) (s ^ n) = algebraMap T (Localization.Away s) a :=
  Iff.rfl

theorem algebraMap_mem_awayGrading {l : ι} {a : T} (ha : a ∈ 𝒜 l) :
    algebraMap T (Localization.Away s) a ∈ awayGrading 𝒜 hs l :=
  ⟨0, a, by simpa using ha, by simp⟩

instance instGradedMonoidAwayGrading : SetLike.GradedMonoid (awayGrading 𝒜 hs) where
  one_mem := ⟨0, 1, by simpa using SetLike.GradedOne.one_mem (A := 𝒜), by simp⟩
  mul_mem := by
    rintro l l' x y ⟨n, a, ha, hxa⟩ ⟨m, b, hb, hyb⟩
    refine ⟨n + m, a * b, ?_, ?_⟩
    · have := SetLike.GradedMul.mul_mem ha hb
      convert this using 2; rw [add_smul]; abel
    · rw [map_mul, ← hxa, ← hyb, pow_add, map_mul]; ring

include hs in
theorem decompose_pow_mul (M : ℕ) (a : T) (e : ι) :
    (decompose 𝒜 (s ^ M * a) (M • d + e) : T) = s ^ M * (decompose 𝒜 a e : T) :=
  coe_decompose_mul_add_of_left_mem 𝒜 (SetLike.pow_mem_graded M hs)

omit hs in
theorem isUnit_algebraMap_pow (n : ℕ) : IsUnit (algebraMap T (Localization.Away s) (s ^ n)) := by
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit s).pow n

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
