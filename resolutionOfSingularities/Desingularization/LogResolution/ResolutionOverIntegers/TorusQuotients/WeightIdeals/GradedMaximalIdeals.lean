import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open DirectSum SetLike

section
variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ) [GradedRing 𝒜]

structure IsGradedMaximal (mm : Ideal A) : Prop where
  hom : mm.IsHomogeneous 𝒜
  ne_top : mm ≠ ⊤
  inv : ∀ (l : ℤ) (h : A), h ∈ 𝒜 l → h ∉ mm → ∃ b ∈ 𝒜 (-l), h * b - 1 ∈ mm

theorem decompose_one_zero : (decompose 𝒜 (1 : A) 0 : A) = 1 :=
  decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem

theorem exists_isGradedMaximal_le [IsNoetherianRing A] (I0 : Ideal A) (h0 : I0.IsHomogeneous 𝒜) (h0t : I0 ≠ ⊤) :
    ∃ mm : Ideal A, I0 ≤ mm ∧ IsGradedMaximal 𝒜 mm := by
  classical
  let S : Set (Ideal A) := {J | J.IsHomogeneous 𝒜 ∧ I0 ≤ J ∧ J ≠ ⊤}
  obtain ⟨mm, ⟨hmh, hI0, hmt⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) S ⟨I0, h0, le_rfl, h0t⟩
  refine ⟨mm, hI0, hmh, hmt, fun l h hl hh => ?_⟩
  let J : HomogeneousIdeal 𝒜 := ⟨mm, hmh⟩ ⊔ ⟨Ideal.span {h}, Ideal.homogeneous_span 𝒜 {h}
    (by rintro x rfl; exact ⟨l, hl⟩)⟩
  have hJ : J.toIdeal = mm ⊔ Ideal.span {h} := HomogeneousIdeal.toIdeal_sup _ _
  have hlt : mm < J.toIdeal := by
    rw [hJ]
    refine lt_of_le_of_ne le_sup_left fun e => hh ?_
    rw [e]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have htop : J.toIdeal = ⊤ := by
    by_contra hne
    exact hmax J.toIdeal ⟨J.isHomogeneous, hI0.trans hlt.le, hne⟩ hlt
  have h1 : (1 : A) ∈ mm ⊔ Ideal.span {h} := by rw [← hJ, htop]; trivial
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨decompose 𝒜 c (-l), SetLike.coe_mem _, ?_⟩
  have hd := congrArg (fun z => (decompose 𝒜 z 0 : A)) hmy
  simp only [decompose_add, DirectSum.add_apply, AddMemClass.coe_add, decompose_one_zero] at hd
  have e0 : (0 : ℤ) = -l + l := by ring
  rw [e0, coe_decompose_mul_add_of_right_mem 𝒜 hl, ← e0] at hd
  have hm0 : (decompose 𝒜 m 0 : A) ∈ mm := hmh 0 hm
  have : h * (decompose 𝒜 c (-l) : A) - 1 = -(decompose 𝒜 m 0 : A) := by
    rw [← hd]; ring
  rw [this]; exact mm.neg_mem hm0

theorem IsGradedMaximal.isPrime {mm : Ideal A} (hm : IsGradedMaximal 𝒜 mm) : mm.IsPrime := by
  refine hm.hom.isPrime_of_homogeneous_mem_or_mem hm.ne_top ?_
  rintro x y ⟨i, hx⟩ ⟨j, hy⟩ hxy
  by_contra hc
  push_neg at hc
  obtain ⟨bx, -, hbx⟩ := hm.inv i x hx hc.1
  obtain ⟨bY, -, hby⟩ := hm.inv j y hy hc.2
  apply hm.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : A) = x * y * (bx * bY) - ((x * bx - 1) * (y * bY) + (y * bY - 1)) := by ring
  rw [e]
  exact mm.sub_mem (mm.mul_mem_right _ hxy) (mm.add_mem (mm.mul_mem_right _ hbx) hby)

def nonmemWeightSubgroup {mm : Ideal A} (hm : IsGradedMaximal 𝒜 mm) : AddSubgroup ℤ where
  carrier := {l | ∃ h ∈ 𝒜 l, h ∉ mm}
  add_mem' := by
    rintro a b ⟨x, hx, hxm⟩ ⟨y, hy, hym⟩
    refine ⟨x * y, SetLike.GradedMul.mul_mem hx hy, fun h => ?_⟩
    rcases (hm.isPrime 𝒜).mem_or_mem h with h | h
    · exact hxm h
    · exact hym h
  zero_mem' := ⟨1, SetLike.GradedOne.one_mem, fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩
  neg_mem' := by
    rintro a ⟨x, hx, hxm⟩
    obtain ⟨b, hb, hbm⟩ := hm.inv a x hx hxm
    refine ⟨b, hb, fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have : (1 : A) = x * b - (x * b - 1) := by ring
    rw [this]; exact mm.sub_mem (mm.mul_mem_left _ h) hbm

theorem exists_weight_dvd_of_isGradedMaximal {mm : Ideal A} (hm : IsGradedMaximal 𝒜 mm) {r : ℕ} (hr : 0 < r) {u : A} (hu : u ∈ 𝒜 r)
    (hum : u ∉ mm) : ∃ w : ℕ, 0 < w ∧ (w : ℤ) ∣ r ∧ (∃ ν ∈ 𝒜 w, ν ∉ mm) ∧
      ∀ (l : ℤ) (h : A), h ∈ 𝒜 l → h ∉ mm → (w : ℤ) ∣ l := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ nonmemWeightSubgroup 𝒜 hm := ⟨r, hr, u, hu, hum⟩
  let w := Nat.find hex
  have hw : 0 < w ∧ (w : ℤ) ∈ nonmemWeightSubgroup 𝒜 hm := Nat.find_spec hex
  have hdvd : ∀ l ∈ nonmemWeightSubgroup 𝒜 hm, (w : ℤ) ∣ l := by
    intro l hl
    have hmod : l % (w : ℤ) ∈ nonmemWeightSubgroup 𝒜 hm := by
      have : l % (w : ℤ) = l - (l / (w : ℤ)) • (w : ℤ) := by
        rw [smul_eq_mul, Int.emod_def]; ring
      rw [this]
      exact (nonmemWeightSubgroup 𝒜 hm).sub_mem hl ((nonmemWeightSubgroup 𝒜 hm).zsmul_mem hw.2 _)
    have h0 : 0 ≤ l % (w : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hw.1.ne')
    have h1 : l % (w : ℤ) < w := Int.emod_lt_of_pos _ (by exact_mod_cast hw.1)
    by_contra hnd
    have hpos : 0 < l % (w : ℤ) := by
      rcases h0.lt_or_eq with h | h
      · exact h
      · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hnd
    have := Nat.find_min hex (m := (l % (w : ℤ)).toNat) (by omega)
    apply this
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg h0]; exact hmod
  obtain ⟨ν, hν, hνm⟩ := hw.2
  exact ⟨w, hw.1, hdvd _ ⟨u, hu, hum⟩, ⟨ν, hν, hνm⟩, fun l h hh hhm => hdvd l ⟨h, hh, hhm⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
