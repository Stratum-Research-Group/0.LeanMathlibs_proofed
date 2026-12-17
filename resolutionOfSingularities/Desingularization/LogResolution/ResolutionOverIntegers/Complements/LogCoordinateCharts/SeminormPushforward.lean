import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

def OneAddIsUnitOfNonUnit (R : Subalgebra Λ L) : Prop := ∀ n ∈ R, ¬ IsUnitIn R n → IsUnitIn R (1 + n)

lemma apply_neg_one (w : LocalSeminorm Λ L) : w.v (-1) = 1 := by
  have h := w.mul (-1) (neg_mem (one_mem _)) (-1) (neg_mem (one_mem _))
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith [sq_nonneg (w.v (-1) - 1)]

lemma apply_neg (w : LocalSeminorm Λ L) {x : L} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h := w.mul (-1) (neg_mem (one_mem _)) x hx
  rw [neg_one_mul, apply_neg_one, one_mul] at h
  exact h

lemma one_le_apply_one_add (w : LocalSeminorm Λ L) {n : L} (hn : n ∈ w.R) (h : w.v n < 1) : 1 ≤ w.v (1 + n) := by
  have h1 := w.add (1 + n) (add_mem (one_mem _) hn) (-n) (neg_mem hn)
  rw [add_neg_cancel_right, w.one, apply_neg w hn] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · linarith

lemma oneAddIsUnitOfNonUnit_point (w : LocalSeminorm Λ L) : OneAddIsUnitOfNonUnit w.R := by
  intro n hn hnu
  have h0 : w.v n = 0 := (w.supp n hn).mpr hnu
  have h1 := one_le_apply_one_add w hn (by rw [h0]; norm_num)
  by_contra hc
  have := (w.supp (1 + n) (add_mem (one_mem _) hn)).mpr hc
  linarith

lemma oneAddIsUnitOfNonUnit_of_isCentredAt (w : LocalSeminorm Λ L) {R : Subalgebra Λ L} (hc : w.IsCentredAt R) : OneAddIsUnitOfNonUnit R := by
  intro n hn hnu
  have h0 : w.v n < 1 := ((hc.2 n hn).2).mpr hnu
  have h1 := one_le_apply_one_add w (hc.1 hn) h0
  by_contra hu
  have := ((hc.2 (1 + n) (add_mem (one_mem _) hn)).2).mpr hu
  linarith

variable (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')

lemma mem_imagePoint {R : Subalgebra Λ L} {y : L'} : y ∈ imagePoint η ρ R ↔ ∃ a : η, (a : L) ∈ R ∧ ρ a = y := by
  simp only [imagePoint, Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]

lemma isUnitIn_of_le {R R' : Subalgebra Λ L} (h : R ≤ R') {x : L} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

variable {η ρ}
variable (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
include hker

lemma isUnitIn_imagePoint_iff {R : Subalgebra Λ L} (hR : R ≤ η) (hloc : OneAddIsUnitOfNonUnit R) (a : η) (ha : (a : L) ∈ R) :
    IsUnitIn (imagePoint η ρ R) (ρ a) ↔ IsUnitIn R (a : L) := by
  constructor
  · rintro ⟨-, hne, hinv⟩
    obtain ⟨b, hb, hbe⟩ := (mem_imagePoint η ρ).mp hinv
    have hab : ρ (a * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hbe, mul_inv_cancel₀ hne, sub_self]
    have hnη := (hker _).mp hab
    have hnR : ((a * b - 1 : η) : L) ∈ R := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one]
      exact sub_mem (mul_mem ha hb) (one_mem _)
    have hnu : ¬ IsUnitIn R ((a * b - 1 : η) : L) := fun h => hnη (isUnitIn_of_le hR h)
    have hu := hloc _ hnR hnu
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, add_sub_cancel] at hu
    obtain ⟨-, hne2, hinv2⟩ := hu
    refine ⟨ha, left_ne_zero_of_mul hne2, ?_⟩
    have : (a : L)⁻¹ = (b : L) * ((a : L) * (b : L))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_comm (b : L), mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul hne2), mul_one]
    rw [this]
    exact mul_mem hb hinv2
  · rintro ⟨-, hne, hinv⟩
    let b : η := ⟨(a : L)⁻¹, hR hinv⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ hne])
    have h1 : ρ a * ρ b = 1 := by rw [← map_mul, hab, map_one]
    refine ⟨(mem_imagePoint η ρ).mpr ⟨a, ha, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact (mem_imagePoint η ρ).mpr ⟨b, hinv, rfl⟩

lemma apply_eq_of_map_eq (w : LocalSeminorm Λ L) (hR : w.R ≤ η) {a b : η} (ha : (a : L) ∈ w.R) (hb : (b : L) ∈ w.R)
    (hab : ρ a = ρ b) : w.v a = w.v b := by
  have key : ∀ a b : η, (a : L) ∈ w.R → (b : L) ∈ w.R → ρ a = ρ b → w.v a ≤ w.v b := by
    intro a b ha hb hab
    have hn : ρ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hnη : ¬ IsUnitIn η ((a : L) - b) := by simpa using (hker _).mp hn
    have hnR : (a : L) - b ∈ w.R := sub_mem ha hb
    have hnu : ¬ IsUnitIn w.R ((a : L) - b) := fun h => hnη (isUnitIn_of_le hR h)
    have h0 : w.v ((a : L) - b) = 0 := (w.supp _ hnR).mpr hnu
    have h1 := w.add (b : L) hb ((a : L) - b) hnR
    rw [add_sub_cancel, h0] at h1
    exact h1.trans (max_le le_rfl (w.nonneg _))
  exact le_antisymm (key a b ha hb hab) (key b a hb ha hab.symm)

end

section
variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']
variable {η : Subalgebra Λ L} {ρ : η →ₐ[Λ] L'}

open Classical in
noncomputable def pushforwardValue (w : LocalSeminorm Λ L) (ρ : η →ₐ[Λ] L') (y : L') : ℝ :=
  if h : ∃ a : η, (a : L) ∈ w.R ∧ ρ a = y then w.v (h.choose : L) else 0

variable (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L))
include hker

lemma pushforwardValue_eq (w : LocalSeminorm Λ L) (hR : w.R ≤ η) (a : η) (ha : (a : L) ∈ w.R) : pushforwardValue w ρ (ρ a) = w.v a := by
  have h : ∃ b : η, (b : L) ∈ w.R ∧ ρ b = ρ a := ⟨a, ha, rfl⟩
  rw [pushforwardValue, dif_pos h]
  exact apply_eq_of_map_eq hker w hR h.choose_spec.1 ha h.choose_spec.2

noncomputable def pushforward (w : LocalSeminorm Λ L) (hR : w.R ≤ η) : LocalSeminorm Λ L' where
  R := imagePoint η ρ w.R
  v := pushforwardValue w ρ
  junk := by
    intro x hx
    rw [pushforwardValue, dif_neg]
    exact fun h => hx ((mem_imagePoint η ρ).mpr h)
  nonneg := by
    intro x
    unfold pushforwardValue
    split_ifs
    · exact w.nonneg _
    · exact le_rfl
  one := by
    rw [← map_one ρ, pushforwardValue_eq hker w hR 1 (by simpa using one_mem w.R)]
    simpa using w.one
  mul := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (mem_imagePoint η ρ).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_imagePoint η ρ).mp hy
    rw [← map_mul, pushforwardValue_eq hker w hR _ (by simpa using mul_mem ha hb), pushforwardValue_eq hker w hR a ha,
      pushforwardValue_eq hker w hR b hb]
    simpa using w.mul _ ha _ hb
  add := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (mem_imagePoint η ρ).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_imagePoint η ρ).mp hy
    rw [← map_add, pushforwardValue_eq hker w hR _ (by simpa using add_mem ha hb), pushforwardValue_eq hker w hR a ha,
      pushforwardValue_eq hker w hR b hb]
    simpa using w.add _ ha _ hb
  triv := by
    intro c
    rw [← ρ.commutes c, pushforwardValue_eq hker w hR _ (by simpa using w.R.algebraMap_mem c)]
    simpa using w.triv c
  supp := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_imagePoint η ρ).mp hx
    rw [pushforwardValue_eq hker w hR a ha, isUnitIn_imagePoint_iff hker hR (oneAddIsUnitOfNonUnit_point w) a ha]
    exact w.supp _ ha

lemma pushforward_point (w : LocalSeminorm Λ L) (hR : w.R ≤ η) : (pushforward hker w hR).R = imagePoint η ρ w.R := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
