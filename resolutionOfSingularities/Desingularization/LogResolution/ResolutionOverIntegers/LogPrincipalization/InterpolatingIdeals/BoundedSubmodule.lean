import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundedSubmodule
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem smul_eq_coe_mul {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem le_or_le_of_sup_eq_span_singleton {R : Subalgebra k K} (hR : IsLocalSubalgebra R) (A B : Submodule R K) (g : K)
    (h : A ⊔ B = Submodule.span R {g}) : A ≤ B ∨ B ≤ A := by
  have hg : g ∈ A ⊔ B := h ▸ Submodule.subset_span rfl
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hg
  subst hab
  have hA : A ≤ Submodule.span R {a + b} := h ▸ le_sup_left
  have hB : B ≤ Submodule.span R {a + b} := h ▸ le_sup_right
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hA ha)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hB hb)
  rw [smul_eq_coe_mul] at hs ht
  by_cases h0 : a + b = 0
  · left
    rw [h0, Submodule.span_singleton_eq_bot.2 rfl] at hA
    exact hA.trans bot_le
  · have hst : (s : K) + (t : K) = 1 := by
      have e : ((s : K) + (t : K) - 1) * (a + b) = 0 := by
        rw [sub_mul, add_mul, hs, ht, one_mul, sub_self]
      have := (mul_eq_zero.1 e).resolve_right h0
      linear_combination this
    rcases hR (s : K) s.2 with hu | hu
    · right
      have hmem : a + b ∈ A := by
        have e : a + b = (⟨(s : K)⁻¹, hu.2.2⟩ : R) • a := by
          rw [smul_eq_coe_mul]; nth_rewrite 2 [← hs]; rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
        rw [e]; exact A.smul_mem _ ha
      exact hB.trans ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    · left
      have ht' : (1 : K) - s = t := by linear_combination -hst
      rw [ht'] at hu
      have hmem : a + b ∈ B := by
        have e : a + b = (⟨(t : K)⁻¹, hu.2.2⟩ : R) • b := by
          rw [smul_eq_coe_mul]; nth_rewrite 2 [← ht]; rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
        rw [e]; exact B.smul_mem _ hb
      exact hA.trans ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

def boundedSubmodule (w : LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R) (u : ℝ) (hu : 0 ≤ u) : Submodule R K where
  carrier := {f | f ∈ R ∧ w.v f ≤ u}
  add_mem' := fun {a b} ha hb =>
    ⟨R.add_mem ha.1 hb.1, (w.add a (hc.1 ha.1) b (hc.1 hb.1)).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨R.zero_mem, by rw [toFun_zero]; exact hu⟩
  smul_mem' := fun r f hf => by
    refine ⟨R.mul_mem r.2 hf.1, ?_⟩
    show w.v ((r : K) * f) ≤ u
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hf.1)]
    calc w.v r * w.v f ≤ 1 * u :=
          mul_le_mul (hc.2 _ r.2).1 hf.2 (w.nonneg _) zero_le_one
      _ = u := one_mul u

variable (w : LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R)

theorem boundedSubmodule_mono {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (h : u ≤ u') : boundedSubmodule w hc u hu ≤ boundedSubmodule w hc u' hu' :=
  fun _ hf => ⟨hf.1, hf.2.trans h⟩

theorem boundedSubmodule_mul_le {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    boundedSubmodule w hc u hu * boundedSubmodule w hc u' hu' ≤ boundedSubmodule w hc (u * u') (mul_nonneg hu hu') := by
  rw [Submodule.mul_le]
  intro m hm n hn
  refine ⟨R.mul_mem hm.1 hn.1, ?_⟩
  rw [w.mul _ (hc.1 hm.1) _ (hc.1 hn.1)]
  exact mul_le_mul hm.2 hn.2 (w.nonneg _) hu

theorem one_le_boundedSubmodule : (1 : Submodule R K) ≤ boundedSubmodule w hc 1 zero_le_one := by
  rw [Submodule.one_le]; exact ⟨R.one_mem, le_of_eq w.one⟩

theorem pow_le_boundedSubmodule {M : Submodule R K} {t : ℝ} (ht : 0 ≤ t) (h : M ≤ boundedSubmodule w hc t ht) :
    ∀ n : ℕ, M ^ n ≤ boundedSubmodule w hc (t ^ n) (pow_nonneg ht n)
  | 0 => by simpa using one_le_boundedSubmodule w hc
  | n + 1 => by
    rw [pow_succ]
    refine Submodule.mul_le.2 fun m hm x hx => ?_
    have := boundedSubmodule_mul_le w hc (pow_nonneg ht n) ht (Submodule.mul_mem_mul (pow_le_boundedSubmodule ht h n hm) (h hx))
    exact ⟨this.1, this.2.trans (le_of_eq (by rw [pow_succ]))⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_pow_of_mem (w : LocalSeminorm k K) {g : K} (hg : g ∈ w.R) : ∀ n : ℕ, w.v (g ^ n) = w.v g ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (w.R.pow_mem hg n) _ hg, toFun_pow_of_mem w hg n, pow_succ]

theorem false_of_le_pow_twelve_of_pow_fourteen_le {t B : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (h1 : B ≤ t ^ 12) (h2 : t ^ 14 ≤ B)
    (h3 : B ≤ max ((B / t ^ 4) ^ 2) (t ^ 16)) : False := by
  have hB : 0 < B := lt_of_lt_of_le (pow_pos ht0 14) h2
  rcases le_max_iff.1 h3 with h | h
  · have h4 : 0 < t ^ 4 := pow_pos ht0 4
    have e : (B / t ^ 4) ^ 2 = B * B / t ^ 8 := by field_simp
    rw [e, le_div_iff₀ (pow_pos ht0 8)] at h
    have h8 : t ^ 8 ≤ B := by nlinarith
    have := pow_lt_pow_right_of_lt_one₀ ht0 ht1 (show 8 < 12 by norm_num)
    linarith
  · have := pow_lt_pow_right_of_lt_one₀ ht0 ht1 (show 14 < 16 by norm_num)
    linarith

set_option maxRecDepth 2048 in
theorem false_of_pow_ten_le_of_le_pow_six (w : LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R) {g : K} (hg : g ∈ R) {t : ℝ}
    (ht : w.v g = t) (ht0 : 0 < t) (ht1 : t < 1) (Λ : Submodule R K) (aP bP : Set K) {mb : K} (hmb : mb ∈ bP)
    (ha : ∀ f ∈ aP, w.v f ≤ w.v mb) (haP : ∀ x ∈ Λ, x * g ^ 4 ∈ aP)
    (hbP : bP ⊆ ↑(Submodule.span R ((↑(Λ ^ 2) : Set K) ∪ ↑((Submodule.span R {g}) ^ 16))))
    (h6 : Λ ≤ (Submodule.span R {g}) ^ 6) (h10 : (Submodule.span R {g}) ^ 10 ≤ Λ) : False := by
  set B := w.v mb with hBdef
  have hB0 : 0 ≤ B := w.nonneg _
  have hgb : Submodule.span R {g} ≤ boundedSubmodule w hc t ht0.le :=
    (Submodule.span_singleton_le_iff_mem _ _).2 ⟨hg, ht.le⟩
  have hP := fun n => pow_le_boundedSubmodule w hc ht0.le hgb n
  have hgR : g ∈ w.R := hc.1 hg
  have hvg4 : w.v (g ^ 4) = t ^ 4 := by rw [toFun_pow_of_mem w hgR, ht]
  have h4 : 0 < t ^ 4 := pow_pos ht0 4
  have hΛB : Λ ≤ boundedSubmodule w hc (B / t ^ 4) (div_nonneg hB0 h4.le) := by
    intro x hx
    have hxR : x ∈ R := (hP 6 (h6 hx)).1
    refine ⟨hxR, ?_⟩
    have := ha _ (haP x hx)
    rw [w.mul _ (hc.1 hxR) _ (w.R.pow_mem hgR 4), hvg4] at this
    rw [le_div_iff₀ h4]; exact this
  have hΛ6 : Λ ≤ boundedSubmodule w hc (t ^ 6) (pow_nonneg ht0.le 6) := h6.trans (hP 6)
  have hub : ∀ (u : ℝ) (hu : 0 ≤ u), Λ ^ 2 ≤ boundedSubmodule w hc u hu → (Submodule.span R {g}) ^ 16 ≤ boundedSubmodule w hc u hu →
      B ≤ u := by
    intro u hu h1 h2
    have hspan : Submodule.span R ((↑(Λ ^ 2) : Set K) ∪ ↑((Submodule.span R {g}) ^ 16)) ≤ boundedSubmodule w hc u hu := by
      rw [Submodule.span_le]; exact Set.union_subset h1 h2
    exact (hspan (hbP hmb)).2
  have hu1 : B ≤ t ^ 12 := by
    refine hub _ (pow_nonneg ht0.le 12) ?_ ?_
    · exact (pow_le_boundedSubmodule w hc _ hΛ6 2).trans (boundedSubmodule_mono w hc _ _ (le_of_eq (by ring)))
    · exact (hP 16).trans (boundedSubmodule_mono w hc _ _ (pow_le_pow_of_le_one ht0.le ht1.le (by norm_num)))
  have hu2 : B ≤ max ((B / t ^ 4) ^ 2) (t ^ 16) := by
    refine hub _ (le_max_of_le_right (pow_nonneg ht0.le 16)) ?_ ?_
    · exact (pow_le_boundedSubmodule w hc _ hΛB 2).trans (boundedSubmodule_mono w hc _ _ (le_max_left _ _))
    · exact (hP 16).trans (boundedSubmodule_mono w hc _ _ (le_max_right _ _))
  have hl : t ^ 14 ≤ B := by
    have hg1 : g ∈ Submodule.span R {g} := Submodule.mem_span_singleton_self g
    have hx : g ^ 10 ∈ Λ := h10 (Submodule.pow_mem_pow _ hg1 10)
    have := ha _ (haP _ hx)
    rw [w.mul _ (w.R.pow_mem hgR 10) _ (w.R.pow_mem hgR 4), toFun_pow_of_mem w hgR, toFun_pow_of_mem w hgR, ht] at this
    calc t ^ 14 = t ^ 10 * t ^ 4 := by ring
      _ ≤ B := this
  exact false_of_le_pow_twelve_of_pow_fourteen_le ht0 ht1 hu1 hl hu2

theorem span_self_eq_one (R : Subalgebra k K) : Submodule.span R (R : Set K) = 1 := by
  apply le_antisymm
  · rw [Submodule.span_le]; intro x hx; exact Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩
  · rw [Submodule.one_le]; exact Submodule.subset_span R.one_mem

theorem span_idealMul_idealPow_unitIdeal (J : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) :
    Submodule.span R (idealMul (idealPow unitIdeal n) J R) = Submodule.span R (J R) := by
  unfold idealMul spanIn
  rw [Submodule.span_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ (1 : Submodule R K) := by
      have : a ∈ (Submodule.span R (unitIdeal R)) ^ n := ha
      rwa [show unitIdeal R = (R : Set K) from rfl, span_self_eq_one, one_pow] at this
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 ha'
    exact Submodule.smul_mem _ y (Submodule.subset_span hb)
  · rw [Submodule.span_le]
    intro b hb
    refine Submodule.subset_span ⟨1, ?_, b, hb, (one_mul b).symm⟩
    show (1 : K) ∈ (Submodule.span R (unitIdeal R)) ^ n
    rw [show unitIdeal R = (R : Set K) from rfl, span_self_eq_one, one_pow]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩

set_option maxRecDepth 2048 in
theorem sup_eq_span_singleton_of_eq_spanIn (π lam : IdealSheaf k K) (u : ℕ) (R : Subalgebra k K) (g : K)
    (h : levelIdeal π lam unitIdeal u 16 R = spanIn R {g}) :
    (Submodule.span R (lam R)) ^ 16 ⊔ (Submodule.span R (π R)) ^ u = Submodule.span R {g} := by
  unfold levelIdeal idealAdd spanIn at h
  have h' := SetLike.coe_injective h
  rw [Submodule.span_union, span_idealMul_idealPow_unitIdeal] at h'
  unfold idealPow at h'
  rw [Submodule.span_eq, Submodule.span_eq] at h'
  exact h'

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundedSubmodule
