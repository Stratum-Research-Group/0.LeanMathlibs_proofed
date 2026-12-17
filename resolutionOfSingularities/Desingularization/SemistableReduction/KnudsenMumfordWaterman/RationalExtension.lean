import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem injective_toRatVec {r : ℕ} : Function.Injective (toRatVec : (Fin r → ℤ) → RatVec r) := by
  intro v w h
  funext i
  have := congrFun h i
  simpa [toRatVec] using this

@[simp] theorem toRatVec_apply {r : ℕ} (v : Fin r → ℤ) (i : Fin r) : toRatVec v i = (v i : ℚ) := rfl

theorem toRatVec_add {r : ℕ} (v w : Fin r → ℤ) : toRatVec (v + w) = toRatVec v + toRatVec w := by
  funext i; simp [toRatVec]

theorem toRatVec_zero {r : ℕ} : toRatVec (0 : Fin r → ℤ) = 0 := by
  funext i; simp [toRatVec]

theorem toRatVec_int_smul {r : ℕ} (a : ℤ) (v : Fin r → ℤ) : toRatVec (a • v) = (a : ℚ) • toRatVec v := by
  funext i; simp [toRatVec]

theorem ratExtendForm_apply {r : ℕ} (f : (Fin r → ℤ) →+ ℤ) (x : RatVec r) :
    ratExtendForm f x = ∑ j, ((f (Pi.single j 1) : ℤ) : ℚ) * x j := by
  simp [ratExtendForm]

theorem ratExtendForm_toRatVec {r : ℕ} (f : (Fin r → ℤ) →+ ℤ) (v : Fin r → ℤ) : ratExtendForm f (toRatVec v) = (f v : ℚ) := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, ratExtendForm_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : Fin r → ℤ) = v j • (Pi.single j 1 : Fin r → ℤ) := by
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [this, map_zsmul, smul_eq_mul]
  push_cast
  simp [toRatVec]
  ring

theorem ratExtendForm_add {r : ℕ} (f f' : (Fin r → ℤ) →+ ℤ) : ratExtendForm (f + f') = ratExtendForm f + ratExtendForm f' := by
  apply LinearMap.ext; intro x
  simp only [ratExtendForm_apply, LinearMap.add_apply, AddMonoidHom.add_apply]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ratExtendMap_apply {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (x : RatVec r) (i : Fin r') :
    ratExtendMap f x i = ratExtendForm ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp f) x := by
  simp [ratExtendMap]

theorem ratExtendMap_toRatVec {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (v : Fin r → ℤ) :
    ratExtendMap f (toRatVec v) = toRatVec (f v) := by
  funext i
  rw [ratExtendMap_apply, ratExtendForm_toRatVec]
  simp [toRatVec]

theorem isIntegral_iff {r : ℕ} (p : RatVec r) : IsIntegral p ↔ ∃ v, p = toRatVec v := by
  constructor
  · intro h
    choose k hk using h
    exact ⟨k, funext fun i => by simp [hk i, toRatVec]⟩
  · rintro ⟨v, rfl⟩ i
    exact ⟨v i, rfl⟩

theorem isIntegral_toRatVec {r : ℕ} (v : Fin r → ℤ) : IsIntegral (toRatVec v) := (isIntegral_iff _).2 ⟨v, rfl⟩

theorem exists_pos_nsmul_isIntegral {r : ℕ} (p : RatVec r) : ∃ d : ℕ, 0 < d ∧ IsIntegral ((d : ℚ) • p) := by
  refine ⟨∏ i, (p i).den, Finset.prod_pos fun i _ => (p i).pos, fun i => ?_⟩
  obtain ⟨e, he⟩ : (p i).den ∣ ∏ i, (p i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨e * (p i).num, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [he]
  push_cast
  rw [mul_comm ((p i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

theorem exists_pos_nsmul_eq_toRatVec {r : ℕ} (p : RatVec r) : ∃ d : ℕ, 0 < d ∧ ∃ v, (d : ℚ) • p = toRatVec v := by
  obtain ⟨d, hd, h⟩ := exists_pos_nsmul_isIntegral p
  exact ⟨d, hd, (isIntegral_iff _).1 h⟩

theorem exists_ratExtendForm_eq_intCast_of_isIntegral {r : ℕ} (f : (Fin r → ℤ) →+ ℤ) (p : RatVec r) (hp : IsIntegral p) :
    ∃ k : ℤ, ratExtendForm f p = k := by
  obtain ⟨v, rfl⟩ := (isIntegral_iff p).1 hp
  exact ⟨f v, ratExtendForm_toRatVec f v⟩

theorem isIntegral_ratExtendMap {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (p : RatVec r) (hp : IsIntegral p) :
    IsIntegral (ratExtendMap f p) := by
  obtain ⟨v, rfl⟩ := (isIntegral_iff p).1 hp
  rw [ratExtendMap_toRatVec]; exact isIntegral_toRatVec _

theorem ratExtendMap_injective {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hf : Function.Injective f) :
    Function.Injective (ratExtendMap f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨d, hd, v, hv⟩ := exists_pos_nsmul_eq_toRatVec x
  have h1 : toRatVec (f v) = 0 := by
    rw [← ratExtendMap_toRatVec, ← hv, map_smul, hx, smul_zero]
  have h2 : f v = 0 := injective_toRatVec (h1.trans toRatVec_zero.symm)
  have h3 : v = 0 := hf (h2.trans (map_zero f).symm)
  rw [h3, toRatVec_zero] at hv
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  exact (smul_eq_zero.1 hv).resolve_left hd'

theorem finiteCone_image_toRatVec {r : ℕ} (S : Finset (Fin r → ℤ)) : finiteCone (S.image toRatVec) = rationalCone S := by
  ext x
  simp only [finiteCone, rationalCone, Set.mem_ofPred_eq]
  rw [exists_congr fun a => by rw [Finset.sum_image fun v _ w _ h => injective_toRatVec h]]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun v => a (toRatVec v), fun v => ha _, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun w => a (fun i => ⌊w i⌋), fun w => ha _, ?_⟩
    refine Finset.sum_congr rfl fun v _ => ?_
    have : (fun i => ⌊toRatVec v i⌋) = v := funext fun i => by simp [toRatVec]
    simp only [this]
    rfl

end Desingularization.SemistableReduction.RationalConeComplexes
