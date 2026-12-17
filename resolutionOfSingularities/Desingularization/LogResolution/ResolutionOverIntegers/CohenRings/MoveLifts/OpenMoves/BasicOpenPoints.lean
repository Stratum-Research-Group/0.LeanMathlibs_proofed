import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

variable {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB)

theorem hom_ext {D : Type*} [CommRing D] {e e' : Localization.Away τ.h →+* D}
    (h1 : e.comp τ.baseMap = e'.comp τ.baseMap) (h2 : ∀ c, e (τ.fiberCoord c) = e' (τ.fiberCoord c)) : e = e' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers τ.h)
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun h1 r
  · intro c
    exact h2 c

theorem exists_isPointOfBasicOpen_of_isUnit {D : Type u} [CommRing D] (f : E →+* D) (β : Fin nB → D)
    (hu : IsUnit (MvPolynomial.eval₂Hom f β τ.h)) : ∃ e, IsPointOfBasicOpen τ f β e := by
  refine ⟨IsLocalization.Away.lift τ.h hu, ?_, fun c => ?_⟩
  · ext x
    simp only [RingHom.comp_apply, ZeroSectionNbhdMap.baseMap]
    rw [IsLocalization.Away.lift_eq]
    simp
  · simp only [ZeroSectionNbhdMap.fiberCoord]
    rw [IsLocalization.Away.lift_eq]
    simp

theorem isUnit_eval₂Hom_localizingPoly_of_isNilpotent {D : Type u} [CommRing D] (e : Localization.Away τ.h →+* D) (f : E →+* D) (β : Fin nB → D)
    (hf : ∀ x, IsNilpotent (f x - e (τ.baseMap x))) (hβ : ∀ c, IsNilpotent (β c - e (τ.fiberCoord c))) :
    IsUnit (MvPolynomial.eval₂Hom f β τ.h) := by
  let mk := Ideal.Quotient.mk (nilradical D)
  have hm : ∀ a b : D, IsNilpotent (a - b) → mk a = mk b := fun a b h =>
    Ideal.Quotient.eq.mpr (mem_nilradical.mpr h)
  have heq : mk.comp (MvPolynomial.eval₂Hom f β) =
      mk.comp (e.comp (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact hm _ _ (hf r)
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact hm _ _ (hβ c)
  have hu : IsUnit (e (algebraMap _ (Localization.Away τ.h) τ.h)) :=
    (IsLocalization.Away.algebraMap_isUnit τ.h).map e
  have hn : IsNilpotent (MvPolynomial.eval₂Hom f β τ.h - e (algebraMap _ (Localization.Away τ.h) τ.h)) := by
    have h := RingHom.congr_fun heq τ.h
    simp only [RingHom.comp_apply] at h
    exact mem_nilradical.mp (Ideal.Quotient.eq.mp h)
  have := IsNilpotent.isUnit_add_left_of_commute hn hu (Commute.all _ _)
  simpa using this

theorem exists_isPointOfBasicOpen_id_zero : ∃ e : Localization.Away τ.h →+* E, IsPointOfBasicOpen τ (RingHom.id E) 0 e := by
  refine exists_isPointOfBasicOpen_of_isUnit τ (RingHom.id E) 0 ?_
  rw [MvPolynomial.eval₂Hom_zero, RingHom.comp_apply, τ.h0]
  exact isUnit_one

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

variable {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB)

theorem comp_map_eq_of_isPointOfBasicOpen_sub (ht0 : IsIdentityOnZeroSection τ) (hadd : IsAdditiveInFiberCoords τ) {D D'' : Type u} [CommRing D] [CommRing D''] (φ : D →+* D'')
    (ρ ρ' : E →+* D) (b b' : Fin nB → D) (eζ eζ' einv ρB : Localization.Away τ.h →+* D)
    (h1 : IsPointOfBasicOpen τ ρ b eζ) (h2 : IsPointOfBasicOpen τ ρ' b' eζ')
    (h3 : IsPointOfBasicOpen τ (eζ'.comp τ.tau) (fun c => - b' c) einv)
    (hnil : ∀ c, IsNilpotent (b c - b' c))
    (hcong : φ.comp (eζ.comp τ.tau) = φ.comp (eζ'.comp τ.tau))
    (hB : IsPointOfBasicOpen τ ρ (fun c => b c - b' c) ρB) :
    φ.comp (ρB.comp τ.tau) = φ.comp ρ' := by
  obtain ⟨e0, he0a, he0b⟩ := exists_isPointOfBasicOpen_id_zero τ
  have ht : e0.comp τ.tau = RingHom.id E := ht0 e0 he0a he0b
  have ht' : ∀ x, e0 (τ.tau x) = x := fun x => RingHom.congr_fun ht x
  have h11 : ∀ x, eζ (τ.baseMap x) = ρ x := fun x => RingHom.congr_fun h1.1 x
  have hres : ∀ x, IsNilpotent (ρB (τ.tau x) - ρ x) := by
    let mk := Ideal.Quotient.mk (nilradical D)
    have hE : mk.comp ρB = mk.comp (ρ.comp e0) := by
      refine hom_ext τ ?_ (fun c => ?_)
      · rw [RingHom.comp_assoc, hB.1, RingHom.comp_assoc, RingHom.comp_assoc, he0a, RingHom.comp_id]
      · simp only [RingHom.comp_apply, hB.2 c, he0b c, Pi.zero_apply, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr (hnil c))
    intro x
    have h := RingHom.congr_fun hE (τ.tau x)
    simp only [RingHom.comp_apply, ht'] at h
    exact mem_nilradical.mp (Ideal.Quotient.eq.mp h)
  obtain ⟨e3, he3a, he3b⟩ := exists_isPointOfBasicOpen_of_isUnit τ (ρB.comp τ.tau) b' (isUnit_eval₂Hom_localizingPoly_of_isNilpotent τ eζ (ρB.comp τ.tau) b'
    (fun x => by rw [RingHom.comp_apply, h11]; exact hres x)
    (fun c => by rw [h1.2 c]; have := (hnil c).neg; rwa [neg_sub] at this))
  have A1 : e3.comp τ.tau = eζ.comp τ.tau := hadd D ρB eζ e3
    (by rw [h1.1, hB.1]) he3a
    (fun c => by rw [h1.2 c, hB.2 c, he3b c]; ring)
  have A2 : einv.comp τ.tau = (ρ'.comp e0).comp τ.tau := hadd D eζ' (ρ'.comp e0) einv
    (by rw [RingHom.comp_assoc, he0a, RingHom.comp_id, h2.1]) h3.1
    (fun c => by simp only [RingHom.comp_apply, he0b c, h2.2 c, h3.2 c, Pi.zero_apply, map_zero]; ring)
  have A3 : (φ.comp einv).comp τ.tau = (φ.comp ((ρB.comp τ.tau).comp e0)).comp τ.tau :=
    hadd D'' (φ.comp e3) (φ.comp ((ρB.comp τ.tau).comp e0)) (φ.comp einv)
    (by rw [RingHom.comp_assoc, RingHom.comp_assoc, he0a, RingHom.comp_id, RingHom.comp_assoc, he3a])
    (by rw [RingHom.comp_assoc, h3.1, RingHom.comp_assoc, A1]; exact hcong.symm)
    (fun c => by simp only [RingHom.comp_apply, he0b c, he3b c, h3.2 c, Pi.zero_apply, map_zero, map_neg]; ring)
  refine RingHom.ext fun x => ?_
  have h := RingHom.congr_fun A3 x
  have h' := RingHom.congr_fun A2 x
  simp only [RingHom.comp_apply, ht'] at h h' ⊢
  rw [← h, h']

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.BasicOpenPointValue
