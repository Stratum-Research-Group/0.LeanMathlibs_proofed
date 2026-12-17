import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PullToExtensionUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

theorem localSeminorm_apply_zero (w : LocalSeminorm k L) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

def centerIdeal (w : LocalSeminorm k L) (B : Subalgebra k L) (hB : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1) : Ideal B where
  carrier := {b | w.v (b : L) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact (w.add _ (hB _ a.2).1 _ (hB _ b.2).1).trans_lt (max_lt ha hb)
  zero_mem' := by simp [localSeminorm_apply_zero]
  smul_mem' c b hb := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hb ⊢
    rw [w.mul _ (hB _ c.2).1 _ (hB _ b.2).1]
    exact (mul_le_of_le_one_left (w.nonneg _) (hB _ c.2).2).trans_lt hb

theorem mem_centerIdeal {w : LocalSeminorm k L} {B : Subalgebra k L} {hB : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1} {b : B} :
    b ∈ centerIdeal w B hB ↔ w.v (b : L) < 1 := Iff.rfl

theorem centerIdeal_isPrime (w : LocalSeminorm k L) (B : Subalgebra k L) (hB : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1) :
    (centerIdeal w B hB).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_centerIdeal]
    simp [w.one]
  · rw [mem_centerIdeal] at hab ⊢
    rw [mem_centerIdeal]
    simp only [Subalgebra.coe_mul] at hab
    rw [w.mul _ (hB _ a.2).1 _ (hB _ b.2).1] at hab
    by_contra h
    push Not at h
    have ha1 := le_antisymm (hB _ a.2).2 h.1
    have hb1 := le_antisymm (hB _ b.2).2 h.2
    rw [ha1, hb1, mul_one] at hab
    exact lt_irrefl _ hab

theorem localSeminorm_eq_one_of_not_mem_centerIdeal {w : LocalSeminorm k L} {B : Subalgebra k L} {hB : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1} {b : B}
    (h : b ∉ centerIdeal w B hB) : w.v (b : L) = 1 := by
  rw [mem_centerIdeal] at h
  exact le_antisymm (hB _ b.2).2 (not_lt.mp h)

theorem isCentredAt_localizationAt_centerIdeal (w : LocalSeminorm k L) (B : Subalgebra k L) (hB : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1) :
    w.IsCentredAt (localizationAt B (centerIdeal w B hB)) := by
  have hp := centerIdeal_isPrime w B hB
  have hunit : ∀ b : B, b ∉ centerIdeal w B hB → IsUnitIn w.R (b : L) := by
    intro b hb
    by_contra h
    have := (w.supp _ (hB _ b.2).1).2 h
    rw [localSeminorm_eq_one_of_not_mem_centerIdeal hb] at this
    exact one_ne_zero this
  have hdiv : ∀ a b : B, b ∉ centerIdeal w B hB → w.v ((a : L) / b) = w.v (a : L) := by
    intro a b hb
    have hbu := hunit b hb
    have hm := w.mul _ (w.R.mul_mem (hB _ a.2).1 hbu.2.2) _ hbu.1
    rw [inv_mul_cancel_right₀ hbu.2.1, localSeminorm_eq_one_of_not_mem_centerIdeal hb, mul_one] at hm
    rw [div_eq_mul_inv, hm]
  refine ⟨?_, fun f hf => ?_⟩
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hB x hx).1
    · exact (hunit b hb).2.2
  · obtain ⟨a, b, hb, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hp).1 hf
    rw [hdiv a b hb]
    refine ⟨(hB _ a.2).2, ⟨fun hlt hU => ?_, fun hnU => ?_⟩⟩
    · obtain ⟨a', b', hb', he⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hp).1 hU.2.2
      have hbu := hunit b hb
      have hb'u := hunit b' hb'
      have hab : (a : L) / b ∈ w.R := by
        rw [div_eq_mul_inv]; exact w.R.mul_mem (hB _ a.2).1 hbu.2.2
      have hab' : (a' : L) / b' ∈ w.R := by
        rw [div_eq_mul_inv]; exact w.R.mul_mem (hB _ a'.2).1 hb'u.2.2
      have h1 : ((a : L) / b) * ((a' : L) / b') = 1 := by rw [← he]; exact mul_inv_cancel₀ hU.2.1
      have h2 := w.mul _ hab _ hab'
      rw [h1, w.one, hdiv a b hb, hdiv a' b' hb'] at h2
      have : w.v (a : L) * w.v (a' : L) < 1 :=
        (mul_le_of_le_one_right (w.nonneg _) (hB _ a'.2).2).trans_lt hlt
      linarith
    · by_contra hge
      have ha : a ∉ centerIdeal w B hB := by rw [mem_centerIdeal]; exact hge
      apply hnU
      have hau := hunit a ha
      refine ⟨(NormalizedBlowupLocalization.mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero hau.2.1 (hunit b hb).2.1, ?_⟩
      rw [inv_div]
      exact (NormalizedBlowupLocalization.mem_localizationAt_iff hp).2 ⟨b, a, ha, rfl⟩
end

theorem homogeneous_induction {k L : Type u} [CommRing k] [Field L] [Algebra k L] {j : ℕ} (G : TorusGrading k L j)
    {B : Subalgebra k L} (hinv : G.IsHomogeneous B) (C : L → Prop) (hhom : ∀ e, ∀ b ∈ B, b ∈ G.pc e → C b) (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y)) : ∀ b ∈ B, C b := by
  intro b hb
  have hb' : b ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B := hinv hb
  exact Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule B) (motive := C) hb'
    (fun e x hx => hhom e x (Submodule.mem_inf.1 hx).2 (Submodule.mem_inf.1 hx).1) h0 hadd
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
