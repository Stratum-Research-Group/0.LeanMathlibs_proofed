import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.MonoidRule
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.ColonIdeals
section

variable {R : Type*} [CommRing R]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal (a' y : R) : Ideal R := Submodule.comap (LinearMap.mulRight R y) (Ideal.span {a'})

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal {a' y r : R} : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y ↔ a' ∣ r * y := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal, Ideal.mem_span_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.exists_colonIdeal_isPrime [IsNoetherianRing R] {a' a : R} (h : ¬ a' ∣ a) :
    ∃ y, ¬ a' ∣ y ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y).IsPrime := by
  obtain ⟨M, ⟨y, hy, hle, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R)
    {I | ∃ y, ¬ a' ∣ y ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' a ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y ∧ I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y} ⟨_, a, h, le_rfl, rfl⟩
  refine ⟨y, hy, hle, ?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal, one_mul]
    exact hy
  · intro r s hrs
    by_cases hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y
    · exact Or.inr hs
    · left
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal] at hs
      have hle2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' (s * y) := by
        intro t ht
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal] at ht ⊢
        rw [show t * (s * y) = s * (t * y) by ring]
        exact Dvd.dvd.mul_left ht s
      have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' (s * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y := by
        by_contra hne
        exact hmax _ ⟨s * y, hs, hle.trans hle2, rfl⟩ (lt_of_le_of_ne hle2 (Ne.symm hne))
      have hr : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' (s * y) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal]
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal] at hrs
        rw [show r * (s * y) = r * s * y by ring]
        exact hrs
      rwa [heq] at hr

section

variable [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.dvd_of_mul_mem_stable {a' y : R} (ha : a' ≠ 0) (q' : Ideal R) (hq0 : q' ≠ ⊥)
    (hst : ∀ w ∈ q', ∃ c ∈ q', w * y = a' * c) : a' ∣ y := by
  let K := FractionRing R
  have ha' : algebraMap R K a' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
  set z : K := algebraMap R K y / algebraMap R K a'
  let N : Submodule R K := Submodule.map (Algebra.linearMap R K) q'
  have hN : N ≠ ⊥ := by
    intro hN
    apply hq0
    rw [eq_bot_iff]
    intro w hw
    have hw' : algebraMap R K w ∈ N := Submodule.mem_map_of_mem hw
    rw [hN, Submodule.mem_bot] at hw'
    exact (Submodule.mem_bot R).mpr ((IsFractionRing.injective R K) (by simpa using hw'))
  have hN' : N.FG := (IsNoetherian.noetherian q').map _
  have hint : IsIntegral R z := by
    refine isIntegral_of_smul_mem_submodule N hN hN' z ?_
    intro n hn
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hn
    obtain ⟨c, hc, hwc⟩ := hst w hw
    refine Submodule.mem_map.mpr ⟨c, hc, ?_⟩
    simp only [Algebra.linearMap_apply, smul_eq_mul, z]
    rw [div_mul_eq_mul_div, eq_div_iff ha', ← map_mul, ← map_mul, mul_comm c, ← hwc]
    congr 1
    ring
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨r, IsFractionRing.injective R K ?_⟩
  simp only [z] at hr
  rw [map_mul, hr]
  rw [mul_div_assoc', mul_div_right_comm, div_self ha', one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal_le_of_isPrime {a' y : R} (ha : a' ≠ 0) (hy : ¬ a' ∣ y) (q' : Ideal R) [q'.IsPrime]
    (hq0 : q' ≠ ⊥) (hle : q' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.colonIdeal a' y ≤ q' := by
  have hex : ∃ p ∈ q', ∃ c, p * y = a' * c ∧ c ∉ q' := by
    by_contra hne
    push Not at hne
    apply hy
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.dvd_of_mul_mem_stable ha q' hq0 fun w hw => ?_
    obtain ⟨c, hc⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal.mp (hle hw))
    exact ⟨c, hne w hw c hc, hc⟩
  obtain ⟨p, hp, c, hpc, hc⟩ := hex
  intro w hw
  obtain ⟨d, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.mem_colonIdeal.mp hw
  have h1 : a' * (w * c) = a' * (p * d) := by
    calc a' * (w * c) = w * (a' * c) := by ring
      _ = w * (p * y) := by rw [hpc]
      _ = p * (w * y) := by ring
      _ = a' * (p * d) := by rw [hd]; ring
  have hwc : w * c = p * d := mul_left_cancel₀ ha h1
  have h2 : w * c ∈ q' := hwc ▸ q'.mul_mem_right d hp
  exact ((Ideal.IsPrime.mem_or_mem inferInstance h2).resolve_right hc)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogRegularSpreading.ColonIdeals
