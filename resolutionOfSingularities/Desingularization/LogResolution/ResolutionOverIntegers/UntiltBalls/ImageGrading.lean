import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open DirectSum

section
variable {ι T S σ : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing T] [CommRing S] [SetLike σ T]
  [AddSubgroupClass σ T] (𝒜 : ι → σ) [GradedRing 𝒜] (φ : T →+* S)

def imageGrading (i : ι) : AddSubgroup S where
  carrier := φ '' (𝒜 i : Set T)
  zero_mem' := ⟨0, zero_mem _, map_zero φ⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add φ a b⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, neg_mem ha, map_neg φ a⟩

theorem map_mem_imageGrading {i : ι} {x : T} (hx : x ∈ 𝒜 i) : φ x ∈ imageGrading 𝒜 φ i := ⟨x, hx, rfl⟩

theorem mem_imageGrading_iff {i : ι} {y : S} : y ∈ imageGrading 𝒜 φ i ↔ ∃ x ∈ 𝒜 i, φ x = y := Iff.rfl

instance instGradedMonoidImageGrading : SetLike.GradedMonoid (imageGrading 𝒜 φ) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one φ⟩
  mul_mem := by
    rintro i i' _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, map_mul φ a b⟩

variable {𝒜 φ}

theorem map_decompose_eq_imageGrading_component (hker : ∀ x, φ x = 0 → ∀ i, φ (decompose 𝒜 x i : T) = 0) (hφ : Function.Surjective φ)
    (d : ⨁ i, imageGrading 𝒜 φ i) :
    ∀ x, φ x = DirectSum.coeAddMonoidHom (imageGrading 𝒜 φ) d → ∀ i, φ (decompose 𝒜 x i : T) = (d i : S) := by
  induction d using DirectSum.induction_on with
  | zero =>
    intro x hx i
    simp only [map_zero] at hx
    simpa using hker x hx i
  | of m a =>
    intro x hx i
    obtain ⟨b, hb, hba⟩ := a.2
    simp only [coeAddMonoidHom_of] at hx
    have h0 : φ (x - b) = 0 := by rw [map_sub, hx]; exact sub_eq_zero.mpr hba.symm
    have h1 := hker _ h0 i
    rw [decompose_sub, DFinsupp.sub_apply, AddSubgroupClass.coe_sub, map_sub, sub_eq_zero] at h1
    rw [h1]
    by_cases hm : m = i
    · subst hm
      rw [decompose_of_mem_same 𝒜 hb, of_eq_same]
      exact hba
    · rw [decompose_of_mem_ne 𝒜 hb hm, of_eq_of_ne (β := fun i => ↥(imageGrading 𝒜 φ i)) m i a (Ne.symm hm)]
      simp
  | add d1 d2 h1 h2 =>
    intro x hx i
    obtain ⟨x1, hx1⟩ := hφ (DirectSum.coeAddMonoidHom (imageGrading 𝒜 φ) d1)
    have hx2 : φ (x - x1) = DirectSum.coeAddMonoidHom (imageGrading 𝒜 φ) d2 := by
      rw [map_sub, hx, hx1, map_add]; abel
    have e1 := h1 x1 hx1 i
    have e2 := h2 (x - x1) hx2 i
    rw [decompose_sub, DFinsupp.sub_apply, AddSubgroupClass.coe_sub, map_sub, e1] at e2
    rw [DFinsupp.add_apply, AddSubgroup.coe_add, ← e2]
    abel

theorem imageGrading_isInternal (hker : ∀ x, φ x = 0 → ∀ i, φ (decompose 𝒜 x i : T) = 0)
    (hφ : Function.Surjective φ) : IsInternal (imageGrading 𝒜 φ) := by
  constructor
  · intro d1 d2 h
    ext i
    obtain ⟨x, hx⟩ := hφ (DirectSum.coeAddMonoidHom (imageGrading 𝒜 φ) d1)
    rw [← map_decompose_eq_imageGrading_component hker hφ d1 x hx i, map_decompose_eq_imageGrading_component hker hφ d2 x (hx.trans h) i]
  · intro y
    obtain ⟨x, rfl⟩ := hφ y
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun x => ∃ d, DirectSum.coeAddMonoidHom (imageGrading 𝒜 φ) d = φ x) ?_ ?_ ?_ x
    · exact ⟨0, by simp⟩
    · intro i a
      exact ⟨of (fun i => imageGrading 𝒜 φ i) i ⟨φ a, map_mem_imageGrading 𝒜 φ a.2⟩, by
        rw [DirectSum.coeAddMonoidHom_of]⟩
    · rintro a b ⟨d, hd⟩ ⟨d', hd'⟩
      exact ⟨d + d', by rw [map_add, hd, hd', map_add]⟩

@[instance_reducible] noncomputable def gradedRingImage (hker : ∀ x, φ x = 0 → ∀ i, φ (decompose 𝒜 x i : T) = 0)
    (hφ : Function.Surjective φ) : GradedRing (imageGrading 𝒜 φ) :=
  { instGradedMonoidImageGrading 𝒜 φ, (imageGrading_isInternal hker hφ).chooseDecomposition with }

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
