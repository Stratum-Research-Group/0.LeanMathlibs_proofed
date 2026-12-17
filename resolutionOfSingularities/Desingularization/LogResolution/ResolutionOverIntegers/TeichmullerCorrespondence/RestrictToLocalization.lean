import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NormalizedBlowupChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

def supportIdeal (w : LocalSeminorm k K) (A : Subalgebra k K) (hA : A ≤ w.R) : Ideal A where
  carrier := {a | w.v (a : K) = 0}
  zero_mem' := by simp [toFun_zero]
  add_mem' := by
    intro a b ha hb
    have := w.add a (hA a.2) b (hA b.2)
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    exact le_antisymm (by rw [ha, hb, max_self] at this; exact this) (w.nonneg _)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    push_cast
    rw [w.mul _ (hA c.2) _ (hA a.2), ha, mul_zero]

theorem supportIdeal_isPrime (w : LocalSeminorm k K) (A : Subalgebra k K) (hA : A ≤ w.R) : (supportIdeal w A hA).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    show w.v ((1 : A) : K) ≠ 0
    simp [w.one]
  · intro a b hab
    have h : w.v ((a : K) * b) = 0 := by simpa [supportIdeal] using hab
    rw [w.mul _ (hA a.2) _ (hA b.2)] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem localizationAt_supportIdeal_le_point (w : LocalSeminorm k K) (A : Subalgebra k K) (hA : A ≤ w.R) : localizationAt A (supportIdeal w A hA) ≤ w.R := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff (supportIdeal_isPrime w A hA)).1 hx
  have hb' : w.v (b : K) ≠ 0 := hb
  have hu : IsUnitIn w.R (b : K) := by
    by_contra h
    exact hb' ((w.supp _ (hA b.2)).2 h)
  rw [div_eq_mul_inv]
  exact mul_mem (hA a.2) hu.2.2

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion

section
variable (w : LocalSeminorm k K) (A : Subalgebra k K) (hA : A ≤ w.R)

theorem inv_mem_localizationAt {x : K} (hx : x ∈ localizationAt A (supportIdeal w A hA)) (hv : w.v x ≠ 0) :
    x⁻¹ ∈ localizationAt A (supportIdeal w A hA) := by
  obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff (supportIdeal_isPrime w A hA)).1 hx
  have hb0 : (b : K) ≠ 0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb
  have hxR : (a : K) / b ∈ w.R := localizationAt_supportIdeal_le_point w A hA hx
  have ha : a ∉ supportIdeal w A hA := by
    intro ha
    apply hv
    have e : (a : K) = (a : K) / b * b := (div_mul_cancel₀ _ hb0).symm
    have h2 : w.v (a : K) = w.v ((a : K) / b) * w.v b := by rw [← w.mul _ hxR _ (hA b.2), ← e]
    have ha' : w.v (a : K) = 0 := ha
    have hbv : w.v (b : K) ≠ 0 := hb
    rw [ha'] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right hbv
  rw [inv_div, div_eq_mul_inv]
  exact mul_mem (le_localizationAt A _ b.2) (NormalizedBlowupLocalization.isUnitIn_localizationAt ha).2.2

open Classical in
noncomputable def restrictToLocalization : LocalSeminorm k K where
  R := localizationAt A (supportIdeal w A hA)
  v := fun x => if x ∈ localizationAt A (supportIdeal w A hA) then w.v x else 0
  junk := fun x hx => if_neg hx
  nonneg := fun x => by split_ifs <;> simp [w.nonneg]
  one := by rw [if_pos (one_mem _)]; exact w.one
  mul := fun x hx y hy => by
    rw [if_pos (mul_mem hx hy), if_pos hx, if_pos hy]
    exact w.mul x (localizationAt_supportIdeal_le_point w A hA hx) y (localizationAt_supportIdeal_le_point w A hA hy)
  add := fun x hx y hy => by
    rw [if_pos (add_mem hx hy), if_pos hx, if_pos hy]
    exact w.add x (localizationAt_supportIdeal_le_point w A hA hx) y (localizationAt_supportIdeal_le_point w A hA hy)
  triv := fun c => by
    split_ifs
    · exact w.triv c
    · exact zero_le_one
  supp := fun x hx => by
    rw [if_pos hx]
    constructor
    · rintro h0 ⟨-, hx0, hxi⟩
      have h1 := w.mul x (localizationAt_supportIdeal_le_point w A hA hx) x⁻¹ (localizationAt_supportIdeal_le_point w A hA hxi)
      rw [mul_inv_cancel₀ hx0, w.one, h0, zero_mul] at h1
      exact one_ne_zero h1
    · intro hnu
      by_contra h0
      apply hnu
      refine ⟨hx, ?_, inv_mem_localizationAt w A hA hx h0⟩
      rintro rfl; exact h0 (toFun_zero w)

theorem restrictToLocalization_point : (restrictToLocalization w A hA).R = localizationAt A (supportIdeal w A hA) := rfl

theorem restrictToLocalization_toFun {x : K} (hx : x ∈ localizationAt A (supportIdeal w A hA)) : (restrictToLocalization w A hA).v x = w.v x := if_pos hx

theorem restrictToLocalization_isCentredAt {R : Subalgebra k K} (hRL : R ≤ localizationAt A (supportIdeal w A hA)) (c : w.IsCentredAt R) :
    (restrictToLocalization w A hA).IsCentredAt R :=
  ⟨hRL, fun f hf => by rw [restrictToLocalization_toFun w A hA (hRL hf)]; exact c.2 f hf⟩

theorem normalizedBlowupChart_le_localizationAt (hB : ChartAxioms k) (hnA : IsNormal A) {T : Set K} (hT : T ⊆ A) {s : K} (hs : s ∈ A)
    (hsv : w.v s ≠ 0) : normalizedBlowupChart A T s ≤ localizationAt A (supportIdeal w A hA) := by
  have hL : IsNormal (localizationAt A (supportIdeal w A hA)) := fun x hx => NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral (supportIdeal_isPrime w A hA) hnA x hx
  apply NormalizedBlowupProperties.normalization_le hB _ hL
  apply Algebra.adjoin_le
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact le_localizationAt A _ hx
  · show f / s ∈ localizationAt A (supportIdeal w A hA)
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A _ (hT hf)) (inv_mem_localizationAt w A hA (le_localizationAt A _ hs) hsv)

theorem le_localizationAt_of_mem_spec_normalizedBlowupChart (hB : ChartAxioms k) (hnA : IsNormal A) {T : Set K} (hT : T ⊆ A) {s : K} (hs : s ∈ A)
    (hsv : w.v s ≠ 0) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec (normalizedBlowupChart A T s)) (c : w.IsCentredAt R₁) :
    R₁ ≤ localizationAt A (supportIdeal w A hA) := by
  intro x hx
  obtain ⟨p1, hp1, rfl⟩ := hR₁
  obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hp1).1 hx
  have hBL := normalizedBlowupChart_le_localizationAt w A hA hB hnA hT hs hsv
  have h1 : w.v (b : K) = 1 := toFun_eq_one_of_isUnitIn c (NormalizedBlowupLocalization.isUnitIn_localizationAt hb)
  rw [div_eq_mul_inv]
  exact mul_mem (hBL a.2) (inv_mem_localizationAt w A hA (hBL b.2) (by rw [h1]; exact one_ne_zero))
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
