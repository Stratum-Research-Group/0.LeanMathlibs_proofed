import Desingularization.FunctorialResolution.NormalizedChartIdeals.FittingNilpotence
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.FormalTubes.KaehlerLocalization.FittingIdeals
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable def restrictAway (Q : BigradedData A K) (e : K) : BigradedData A (Localization.Away e) where
  piece ν := (Q.piece ν).map (IsScalarTower.toAlgHom A K (Localization.Away e)).toLinearMap
  one_mem_piece := Submodule.mem_map.2 ⟨1, Q.one_mem_piece, by simp⟩
  mul_mem_piece ν ν' x y hx hy := by
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hy
    exact Submodule.mem_map.2 ⟨a * b, Q.mul_mem_piece _ _ _ _ ha hb, by simp⟩
  piece_step n n' := Submodule.map_mono (Q.piece_step n n')
  baseIdeal := Q.baseIdeal

theorem algebraMap_mem_restrictAway (Q : BigradedData A K) (e : K) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    algebraMap K (Localization.Away e) x ∈ (restrictAway Q e).piece ν := by
  exact Submodule.mem_map.2 ⟨x, hx, rfl⟩

theorem restrictAway_isRestriction (Q : BigradedData A K) (e : K) : IsRestriction Q e (restrictAway Q e) := by
  refine ⟨rfl, fun ν => ?_⟩
  show ((Q.piece ν).map (IsScalarTower.toAlgHom A K (Localization.Away e)).toLinearMap : Set (Localization.Away e)) = _
  rw [Submodule.map_coe]
  rfl

noncomputable def mapAwayCoefficients (e : K) : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[A] AddMonoidAlgebra (Localization.Away e) (ℕ × ℕ) :=
  AddMonoidAlgebra.mapAlgHom (ℕ × ℕ) (IsScalarTower.toAlgHom A K (Localization.Away e))

theorem mapAwayCoefficients_single (e : K) (ν : ℕ × ℕ) (x : K) :
    mapAwayCoefficients (A := A) e (AddMonoidAlgebra.single ν x) = AddMonoidAlgebra.single ν (algebraMap K _ x) := by
  simp [mapAwayCoefficients]

theorem reesAlgebra_map_eq_restrictAway (Q : BigradedData A K) (e : K) : Q.bigradedAlgebra.map (mapAwayCoefficients e) = (restrictAway Q e).bigradedAlgebra := by
  rw [BigradedData.bigradedAlgebra, BigradedData.bigradedAlgebra, AlgHom.map_adjoin]
  congr 1
  ext f
  constructor
  · rintro ⟨g, ⟨ν, x, hx, rfl⟩, rfl⟩
    exact ⟨ν, algebraMap K _ x, algebraMap_mem_restrictAway Q e hx, by
      simp only [bigradedMonomial]; exact mapAwayCoefficients_single e ν x⟩
  · rintro ⟨ν, y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨bigradedMonomial ν x, ⟨ν, x, hx, rfl⟩, by
      simp only [bigradedMonomial]; exact mapAwayCoefficients_single e ν x⟩

noncomputable def restrictReesAlgebra (Q : BigradedData A K) (e : K) : Q.bigradedAlgebra →ₐ[A] (restrictAway Q e).bigradedAlgebra :=
  (Subalgebra.equivOfEq _ _ (reesAlgebra_map_eq_restrictAway Q e)).toAlgHom.comp ((mapAwayCoefficients e).subalgebraMap Q.bigradedAlgebra)

theorem coe_restrictReesAlgebra (Q : BigradedData A K) (e : K) (f : Q.bigradedAlgebra) :
    ((restrictReesAlgebra Q e f : (restrictAway Q e).bigradedAlgebra) : AddMonoidAlgebra (Localization.Away e) (ℕ × ℕ)) =
      mapAwayCoefficients (A := A) e (f : AddMonoidAlgebra K (ℕ × ℕ)) := rfl

theorem restrictReesAlgebra_surjective (Q : BigradedData A K) (e : K) : Function.Surjective (restrictReesAlgebra Q e) := by
  exact (Subalgebra.equivOfEq _ _ (reesAlgebra_map_eq_restrictAway Q e)).surjective.comp
    (AlgHom.subalgebraMap_surjective _ _)

theorem restrictReesAlgebra_elem (Q : BigradedData A K) (e : K) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν)
    (hx' : algebraMap K (Localization.Away e) x ∈ (restrictAway Q e).piece ν) : restrictReesAlgebra Q e (Q.generator hx) = (restrictAway Q e).generator hx' := by
  apply Subtype.ext
  rw [coe_restrictReesAlgebra, coe_reesMonomial, coe_reesMonomial, mapAwayCoefficients_single]

theorem algebraMap_idempotent_away_eq_one {e : K} (hidem : IsIdempotentElem e) : algebraMap K (Localization.Away e) e = 1 := by
  have hu : IsUnit (algebraMap K (Localization.Away e) e) := IsLocalization.Away.algebraMap_isUnit e
  apply hu.mul_left_cancel
  rw [← map_mul, hidem.eq, mul_one]

theorem restrictAway_elem_eq_one (Q : BigradedData A K) {e : K} (he : e ∈ Q.piece 0) (hidem : IsIdempotentElem e) :
    (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e he) = 1 := by
  apply Subtype.ext
  rw [coe_reesMonomial, algebraMap_idempotent_away_eq_one hidem]
  rfl

theorem elem_mul_eq_zero_of_restrictReesAlgebra_eq_zero (Q : BigradedData A K) {e : K} (he : e ∈ Q.piece 0) (hidem : IsIdempotentElem e) (f : Q.bigradedAlgebra)
    (hf : restrictReesAlgebra Q e f = 0) : Q.generator he * f = 0 := by
  have hf' : mapAwayCoefficients (A := A) e (f : AddMonoidAlgebra K (ℕ × ℕ)) = 0 := by
    rw [← coe_restrictReesAlgebra, hf]; rfl
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_reesMonomial, ZeroMemClass.coe_zero]
  ext ν
  have hν := congrArg (fun F => AddMonoidAlgebra.coeff F ν) hf'
  simp only [mapAwayCoefficients, AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_zero] at hν
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) _ _).1 hν
  have hn' : e ^ n * (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν = 0 := hn
  have hec : e * (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν = 0 := by
    cases n with
    | zero => rw [pow_zero, one_mul] at hn'; rw [hn', mul_zero]
    | succ n => rwa [hidem.pow_succ_eq] at hn'
  simpa [AddMonoidAlgebra.coeff_single_zero_mul] using hec

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (e : K)
  {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

theorem restrictReesAlgebra_elem_mul : restrictReesAlgebra Q e (Q.generator h₁ * Q.generator h₂) = (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₁) * (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₂) := by
  rw [map_mul, restrictReesAlgebra_elem, restrictReesAlgebra_elem]

noncomputable def restrictChart : Q.Chart h₁ h₂ →+* (restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂) :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂)
    (g := (algebraMap (restrictAway Q e).bigradedAlgebra ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂))).comp
      (restrictReesAlgebra Q e).toRingHom)
    (by
      show IsUnit (algebraMap _ _ (restrictReesAlgebra Q e (Q.generator h₁ * Q.generator h₂)))
      rw [restrictReesAlgebra_elem_mul]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem restrictChart_algebraMap (f : Q.bigradedAlgebra) : restrictChart Q e h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) f) =
    algebraMap (restrictAway Q e).bigradedAlgebra ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂)) (restrictReesAlgebra Q e f) := by
  exact IsLocalization.Away.lift_eq _ _ f

theorem restrictChart_algebraMap_base (r : A) : restrictChart Q e h₁ h₂ (algebraMap A (Q.Chart h₁ h₂) r) =
    algebraMap A ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂)) r := by
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), restrictChart_algebraMap,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

theorem restrictChart_elem_idempotent {e : K} (he : e ∈ Q.piece 0) (hidem : IsIdempotentElem e) :
    restrictChart Q e h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he)) = 1 := by
  rw [restrictChart_algebraMap, restrictReesAlgebra_elem Q e he (algebraMap_mem_restrictAway Q e he),
    restrictAway_elem_eq_one Q he hidem, map_one]

theorem restrictChart_chartParameter : restrictChart Q e h₁ h₂ (Q.chartParameter h₁ h₂) = (restrictAway Q e).chartParameter (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂) := by
  have hs := restrictReesAlgebra_elem_mul Q e h₁ h₂
  have hinv : restrictChart Q e h₁ h₂ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
      IsLocalization.Away.invSelf ((restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₁) *
        (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₂)) := by
    refine left_inv_eq_right_inv ?_ (IsLocalization.Away.mul_invSelf _)
    calc _ = restrictChart Q e h₁ h₂ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) *
          restrictChart Q e h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) := by
            rw [restrictChart_algebraMap, hs]
      _ = 1 := by
            rw [← map_mul, mul_comm (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)),
              IsLocalization.Away.mul_invSelf, map_one]
  rw [BigradedData.chartParameter, BigradedData.chartParameter, map_mul, restrictChart_algebraMap, hinv, map_mul,
    restrictReesAlgebra_elem Q e _ ((restrictAway Q e).piece_step 0 n' (algebraMap_mem_restrictAway Q e h₂)),
    restrictReesAlgebra_elem Q e h₁ (algebraMap_mem_restrictAway Q e h₁)]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) {e : K}
  {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

theorem restrictChart_isLocalization (he : e ∈ Q.piece 0) (hidem : IsIdempotentElem e) :
    letI := (restrictChart Q e h₁ h₂).toAlgebra
    IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he))
      ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂)) := by
  letI := (restrictChart Q e h₁ h₂).toAlgebra
  have hε : restrictChart Q e h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he)) = 1 :=
    restrictChart_elem_idempotent (Q := Q) (h₁ := h₁) (h₂ := h₂) he hidem
  have hker := elem_mul_eq_zero_of_restrictReesAlgebra_eq_zero Q he hidem
  have hs := restrictReesAlgebra_elem_mul Q e h₁ h₂
  have key : ∀ w : Q.Chart h₁ h₂, restrictChart Q e h₁ h₂ w = 0 →
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he) * w = 0 := by
    intro w hw
    obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (Q.generator h₁ * Q.generator h₂) w
    have h0 : algebraMap (restrictAway Q e).bigradedAlgebra
        ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂))
        (restrictReesAlgebra Q e x) = 0 := by
      rw [← restrictChart_algebraMap, ← hx, map_mul, hw, zero_mul]
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers ((restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₁) *
      (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₂))) _ _).1 h0
    have hj' : restrictReesAlgebra Q e ((Q.generator h₁ * Q.generator h₂) ^ j * x) = 0 := by
      rw [map_mul, map_pow, hs]; exact hj
    have h3 := hker _ hj'
    have h4 : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he) * w *
        (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) ^ k *
          algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) ^ j) = 0 := by
      calc _ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)
            (Q.generator he * ((Q.generator h₁ * Q.generator h₂) ^ j * x)) := by
              rw [map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (Q.generator he),
                map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) ((Q.generator h₁ * Q.generator h₂) ^ j) x,
                map_pow (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (Q.generator h₁ * Q.generator h₂) j, ← hx]
              ring
        _ = 0 := by rw [h3, map_zero]
    have hu : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) ^ k *
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) ^ j) :=
      ((IsLocalization.Away.algebraMap_isUnit _).pow k).mul ((IsLocalization.Away.algebraMap_isUnit _).pow j)
    exact hu.mul_left_eq_zero.1 h4
  refine (isLocalization_iff (M := Submonoid.powers _) (S := _)).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (restrictChart Q e h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he) ^ n))
    rw [map_pow, hε, one_pow]
    exact isUnit_one
  · intro z
    obtain ⟨k, y, hy⟩ := IsLocalization.Away.surj ((restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₁) *
      (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₂)) z
    obtain ⟨x, rfl⟩ := restrictReesAlgebra_surjective Q e y
    refine ⟨(IsLocalization.mk' (Q.Chart h₁ h₂) x
      (⟨(Q.generator h₁ * Q.generator h₂) ^ k, k, rfl⟩ : Submonoid.powers (Q.generator h₁ * Q.generator h₂)), 1), ?_⟩
    show z * restrictChart Q e h₁ h₂ 1 = restrictChart Q e h₁ h₂ (IsLocalization.mk' _ x _)
    rw [map_one, mul_one]
    have hm : IsLocalization.mk' (Q.Chart h₁ h₂) x
        (⟨(Q.generator h₁ * Q.generator h₂) ^ k, k, rfl⟩ : Submonoid.powers (Q.generator h₁ * Q.generator h₂)) *
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) ((Q.generator h₁ * Q.generator h₂) ^ k) =
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) x := IsLocalization.mk'_spec _ _ _
    have hU : algebraMap (restrictAway Q e).bigradedAlgebra
        ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂))
        ((restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₁) *
          (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₂)) ^ k =
        restrictChart Q e h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) ((Q.generator h₁ * Q.generator h₂) ^ k)) := by
      rw [restrictChart_algebraMap, map_pow, hs, map_pow]
    have hu : IsUnit (algebraMap (restrictAway Q e).bigradedAlgebra
        ((restrictAway Q e).Chart (algebraMap_mem_restrictAway Q e h₁) (algebraMap_mem_restrictAway Q e h₂))
        ((restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₁) *
          (restrictAway Q e).generator (algebraMap_mem_restrictAway Q e h₂)) ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit _).pow k
    apply hu.mul_right_cancel
    rw [hy, hU, ← map_mul, hm, restrictChart_algebraMap]
  · intro w₁ w₂ h
    refine ⟨⟨algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator he), 1, pow_one _⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    apply key
    rw [RingHom.map_sub]
    exact sub_eq_zero.2 h

end

end Desingularization.FunctorialResolution.NormalizedChartIdeals
