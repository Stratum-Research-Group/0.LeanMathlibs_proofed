import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IdealNormIntegralClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSeminormProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

noncomputable def rpow (w : LocalSeminorm k K) (t : ℝ) (ht : 0 < t) : LocalSeminorm k K where
  R := w.R
  v x := w.v x ^ t
  junk x hx := by simp only [w.junk x hx, Real.zero_rpow ht.ne']
  nonneg x := Real.rpow_nonneg (w.nonneg x) t
  one := by simp only [w.one, Real.one_rpow]
  mul x hx y hy := by simp only [w.mul x hx y hy, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  add x hx y hy := by
    have := w.add x hx y hy
    rcases le_total (w.v x) (w.v y) with h | h
    · rw [max_eq_right h] at this
      exact (Real.rpow_le_rpow (w.nonneg _) this ht.le).trans (le_max_right _ _)
    · rw [max_eq_left h] at this
      exact (Real.rpow_le_rpow (w.nonneg _) this ht.le).trans (le_max_left _ _)
  triv c := Real.rpow_le_one (w.nonneg _) (w.triv c) ht.le
  supp x hx := by rw [Real.rpow_eq_zero (w.nonneg x) ht.ne']; exact w.supp x hx

theorem rpow_isCentredAt_iff (w : LocalSeminorm k K) (t : ℝ) (ht : 0 < t) (R : Subalgebra k K) :
    (rpow w t ht).IsCentredAt R ↔ w.IsCentredAt R := by
  have kle : ∀ x, w.v x ^ t ≤ 1 ↔ w.v x ≤ 1 := fun x => by
    have := Real.rpow_le_rpow_iff (w.nonneg x) zero_le_one ht
    rwa [Real.one_rpow] at this
  have klt : ∀ x, w.v x ^ t < 1 ↔ w.v x < 1 := fun x => by
    have := Real.rpow_lt_rpow_iff (w.nonneg x) zero_le_one ht
    rwa [Real.one_rpow] at this
  unfold LocalSeminorm.IsCentredAt
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    have := h2 f hf
    exact ⟨(kle f).1 this.1, (klt f).symm.trans this.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    have := h2 f hf
    exact ⟨(kle f).2 this.1, (klt f).trans this.2⟩

theorem exists_isRpow_isCentredAt_iff_idealNorm_eq (w : LocalSeminorm k K) (t : ℝ) (ht : 0 < t) : ∃ w', IsRpow w w' t ∧
    (∀ R, w'.IsCentredAt R ↔ w.IsCentredAt R) ∧ ∀ W J, IsNormalVariety W → IsCoherentIdeal W J → idealNorm W J w' = idealNorm W J w ^ t := by
  refine ⟨rpow w t ht, ⟨rfl, fun _ => rfl⟩, rpow_isCentredAt_iff w t ht, fun W J hW hJ => ?_⟩
  by_cases h : ∃ R ∈ W, w.IsCentredAt R
  · obtain ⟨R, hR, c⟩ := h
    obtain ⟨g, hg, S, -, hb, e⟩ := exists_idealNorm_eq_toFun_max hW hJ hR c
    rw [e]
    exact idealNorm_eq_toFun_of_le hW hR ((rpow_isCentredAt_iff w t ht R).2 c) hg fun f hf =>
      Real.rpow_le_rpow (w.nonneg _) (hb f hf).2 ht.le
  · have e1 : ∀ w₀ : LocalSeminorm k K, (∀ R, w₀.IsCentredAt R → w.IsCentredAt R) → idealNorm W J w₀ = 0 := by
      intro w₀ hw₀
      unfold idealNorm
      have : {s | ∃ R ∈ W, w₀.IsCentredAt R ∧ ∃ f ∈ J R, s = w₀.v f} = ∅ := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R, hR, c, -⟩
        exact h ⟨R, hR, hw₀ R c⟩
      rw [this, Real.sSup_empty]
    rw [e1 _ fun R c => (rpow_isCentredAt_iff w t ht R).1 c, e1 w fun _ c => c, Real.zero_rpow ht.ne']

theorem mem_prime_iff_not_isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    a ∈ p ↔ ¬ IsUnitIn (localizationAt A p) (a : K) := by
  constructor
  · intro ha hu
    obtain ⟨x, y, hy, hxy⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing.mem_localizationAt_iff hp).1 hu.2.2
    have hy0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing.coe_ne_zero_of_not_mem hy
    have e : (y : K) = a * x := by
      rw [eq_div_iff hy0] at hxy
      field_simp [hu.2.1] at hxy
      linear_combination hxy
    have : y = a * x := Subtype.ext (by rw [e]; rfl)
    exact hy (this ▸ p.mul_mem_right x ha)
  · intro hn
    by_contra ha
    exact hn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing.isUnitIn_localizationAt ha)

theorem ext_of_mem_spec {w w' : LocalSeminorm k K} {A : Subalgebra k K} (h : w.R ∈ spec A) (h' : w'.R ∈ spec A)
    (hv : ∀ f ∈ A, w.v f = w'.v f) : w = w' := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨p', hp', e'⟩ := h'
  have key : ∀ (u : LocalSeminorm k K) (q : Ideal A), q.IsPrime → u.R = localizationAt A q → ∀ a : A, a ∈ q ↔ u.v a = 0 := by
    intro u q hq hu a
    have ha : (a : K) ∈ u.R := by rw [hu]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.le_localizationAt A q a.2
    rw [mem_prime_iff_not_isUnitIn_localizationAt hq, ← hu]
    exact (u.supp a ha).symm
  have hpp : p = p' := Ideal.ext fun a => by rw [key w p hp e, key w' p' hp' e', hv a a.2]
  subst hpp
  have hR : w.R = w'.R := e.trans e'.symm
  have hvv : w.v = w'.v := by
    funext x
    by_cases hx : x ∈ w.R
    · have hx' := hx
      rw [e] at hx'
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing.mem_localizationAt_iff hp).1 hx'
      have hbw : IsUnitIn w.R (b : K) := by rw [e]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing.isUnitIn_localizationAt hb
      have hbw' : IsUnitIn w'.R (b : K) := by rw [e']; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing.isUnitIn_localizationAt hb
      have hx2 : (a : K) / b ∈ w'.R := hR ▸ hx
      have m1 := w.mul _ hx _ hbw.1
      have m2 := w'.mul _ hx2 _ hbw'.1
      rw [div_mul_cancel₀ _ hbw.2.1] at m1 m2
      have n2 : w'.v b ≠ 0 := fun h0 => ((w'.supp _ hbw'.1).1 h0) hbw'
      rw [hv b b.2, hv a a.2] at m1
      exact mul_right_cancel₀ n2 (m1.symm.trans m2)
    · rw [w.junk x hx, w'.junk x (hR ▸ hx)]
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  dsimp only at hR hvv
  subst hR hvv
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSeminormProperties
