import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayGrading

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open DirectSum

section
variable {ι T σ : Type*} [DecidableEq ι] [AddCommGroup ι] [CommRing T] [SetLike σ T]
  [AddSubgroupClass σ T] {𝒜 : ι → σ} [GradedRing 𝒜] {s : T} {d : ι} (hs : s ∈ 𝒜 d)

theorem exists_coe_awayGrading_eq (x : Localization.Away s) :
    ∃ D : ⨁ l, awayGrading 𝒜 hs l, DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D = x := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) x
  simp only at h
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_pow (s := s) n).exists_right_inv
  have key : ∀ b : T, ∃ D : ⨁ l, awayGrading 𝒜 hs l,
      DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D = algebraMap T (Localization.Away s) b * u := by
    intro b
    refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun b => ∃ D : ⨁ l, awayGrading 𝒜 hs l,
      DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D = algebraMap T (Localization.Away s) b * u) ?_ ?_ ?_ b
    · exact ⟨0, by simp⟩
    · intro i c
      refine ⟨of (fun l => awayGrading 𝒜 hs l) (i - n • d) ⟨algebraMap T _ c * u, n, c, ?_, ?_⟩, ?_⟩
      · rw [sub_add_cancel]; exact c.2
      · rw [mul_assoc, mul_comm u, hu, mul_one]
      · rw [DirectSum.coeAddMonoidHom_of]
    · rintro b c ⟨D, hD⟩ ⟨D', hD'⟩
      exact ⟨D + D', by rw [map_add, hD, hD', map_add, add_mul]⟩
  obtain ⟨D, hD⟩ := key a
  refine ⟨D, hD.trans ?_⟩
  rw [← h, mul_assoc, hu, mul_one]

theorem algebraMap_eq_zero_iff (a : T) :
    algebraMap T (Localization.Away s) a = 0 ↔ ∃ M : ℕ, s ^ M * a = 0 := by
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers s)]
  constructor
  · rintro ⟨⟨_, M, rfl⟩, h⟩; exact ⟨M, h⟩
  · rintro ⟨M, h⟩; exact ⟨⟨s ^ M, M, rfl⟩, h⟩

theorem eq_of_algebraMap_pow_mul_eq {M : ℕ} {x y : Localization.Away s} (h : algebraMap T _ (s ^ M) * x = algebraMap T _ (s ^ M) * y) :
    x = y := (isUnit_algebraMap_pow M).mul_left_cancel h

theorem algebraMap_decompose_eq_awayGrading_component (D : ⨁ l, awayGrading 𝒜 hs l) : ∀ (n : ℕ) (a : T),
    DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D * algebraMap T _ (s ^ n) = algebraMap T _ a →
    ∀ l, algebraMap T (Localization.Away s) (decompose 𝒜 a (l + n • d) : T) =
      (D l : Localization.Away s) * algebraMap T _ (s ^ n) := by
  induction D using DirectSum.induction_on with
  | zero =>
    intro n a h l
    rw [map_zero, zero_mul, eq_comm, algebraMap_eq_zero_iff] at h
    obtain ⟨M, hM⟩ := h
    apply eq_of_algebraMap_pow_mul_eq (M := M)
    rw [← map_mul, ← decompose_pow_mul hs, hM]
    simp
  | of m y =>
    intro n a h l
    obtain ⟨k, c, hc, hyc⟩ := y.2
    rw [DirectSum.coeAddMonoidHom_of] at h
    have h1 : algebraMap T (Localization.Away s) (s ^ k * a - s ^ n * c) = 0 := by
      rw [map_sub, map_mul, map_mul, ← h, ← hyc]; ring
    obtain ⟨M, hM⟩ := (algebraMap_eq_zero_iff _).mp h1
    have hM' : s ^ (M + k) * a - s ^ (M + n) * c = 0 := by rw [← hM]; ring
    have h2 : (decompose 𝒜 (s ^ (M + k) * a) ((M + k) • d + (l + n • d)) : T) -
        (decompose 𝒜 (s ^ (M + n) * c) ((M + k) • d + (l + n • d)) : T) = 0 := by
      rw [← AddSubgroupClass.coe_sub, ← DFinsupp.sub_apply, ← decompose_sub, hM']; simp
    have hE : (M + k) • d + (l + n • d) = (M + n) • d + (l + k • d) := by simp only [add_smul]; abel
    rw [decompose_pow_mul hs, hE, decompose_pow_mul hs, sub_eq_zero] at h2
    by_cases hlm : l = m
    · subst hlm
      rw [decompose_of_mem_same 𝒜 hc] at h2
      rw [of_eq_same]
      apply eq_of_algebraMap_pow_mul_eq (M := M + k)
      rw [← map_mul, h2, map_mul, ← hyc]
      simp only [pow_add, map_mul]; ring
    · have hne : m + k • d ≠ l + k • d := fun e => hlm (add_right_cancel e).symm
      rw [decompose_of_mem_ne 𝒜 hc hne, mul_zero] at h2
      rw [of_eq_of_ne (β := fun l => ↥(awayGrading 𝒜 hs l)) m l y hlm, ZeroMemClass.coe_zero, zero_mul]
      apply eq_of_algebraMap_pow_mul_eq (M := M + k)
      rw [← map_mul, h2]; simp
  | add D1 D2 ih1 ih2 =>
    intro n a h l
    obtain ⟨⟨a1, ⟨_, n1, rfl⟩⟩, h1⟩ :=
      IsLocalization.surj (Submonoid.powers s) (DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D1)
    simp only at h1
    have h2 : DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D2 * algebraMap T _ (s ^ (n + n1)) =
        algebraMap T _ (s ^ n1 * a - s ^ n * a1) := by
      rw [map_add] at h
      rw [map_sub, map_mul, map_mul, ← h, ← h1, pow_add, map_mul]; ring
    have e1 := ih1 n1 a1 h1 l
    have e2 := ih2 (n + n1) _ h2 l
    have hE1 : l + (n + n1) • d = n1 • d + (l + n • d) := by simp only [add_smul]; abel
    have hE2 : l + (n + n1) • d = n • d + (l + n1 • d) := by simp only [add_smul]; abel
    rw [decompose_sub, DFinsupp.sub_apply, AddSubgroupClass.coe_sub, map_sub] at e2
    have e3 : (decompose 𝒜 (s ^ n1 * a) (l + (n + n1) • d) : T) = s ^ n1 * (decompose 𝒜 a (l + n • d) : T) := by
      rw [hE1]; exact decompose_pow_mul hs _ _ _
    have e4 : (decompose 𝒜 (s ^ n * a1) (l + (n + n1) • d) : T) = s ^ n * (decompose 𝒜 a1 (l + n1 • d) : T) := by
      rw [hE2]; exact decompose_pow_mul hs _ _ _
    rw [e3, e4, map_mul, map_mul, e1] at e2
    apply eq_of_algebraMap_pow_mul_eq (M := n1)
    rw [DFinsupp.add_apply, AddSubgroup.coe_add]
    rw [pow_add, map_mul] at e2
    linear_combination e2

theorem awayGrading_isInternal : IsInternal (awayGrading 𝒜 hs) := by
  constructor
  · intro D1 D2 h
    ext l
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers s) (DirectSum.coeAddMonoidHom (awayGrading 𝒜 hs) D1)
    simp only at ha
    have e1 := algebraMap_decompose_eq_awayGrading_component hs D1 n a ha l
    have e2 := algebraMap_decompose_eq_awayGrading_component hs D2 n a (h ▸ ha) l
    exact (isUnit_algebraMap_pow n).mul_right_cancel (e1.symm.trans e2)
  · exact exists_coe_awayGrading_eq hs

@[instance_reducible] noncomputable def gradedRingAway : GradedRing (awayGrading 𝒜 hs) :=
  { instGradedMonoidAwayGrading hs, (awayGrading_isInternal hs).chooseDecomposition with }

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
