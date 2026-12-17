import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffsIn
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable {k K K' : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isLogCoordinateSystem_of_isLogTaylorTranslation (hBallTranslationProperties : BallTranslationProperties k) {L : Type u} [Field L] [Algebra k L] (π : IdealSheaf k L) (R : Subalgebra k L) (g : L)
    (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0) (hπ : π R = spanIn R {g}) (C₀ : LogCoordinates R (π R))
    (τ : L →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C₀.r ⊕ Fin C₀.c ⊕ Fin C₀.d) L)
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTaylorTranslation C₀ 1 τ) :
    IsLogCoordinateSystem π R (logCoords C₀.e C₀.y C₀.W) (logCoordFlags C₀.r C₀.c C₀.d) τ := by
  have hsub : π R ⊆ R := by
    rw [hπ]
    exact spanIn_singleton_subset hg
  have hex : ∃ f ∈ π R, f ≠ 0 := ⟨g, by rw [hπ]; exact self_mem_spanIn g, hg0⟩
  exact ((hBallTranslationProperties.pt π R C₀ hR hsub hex).2 τ hτ0).mp hτT

theorem exists_taylor_comp_eq_subst_mapCoeffs (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (R : Subalgebra k K)
    (π : IdealSheaf k K) (g : K) (R' : Subalgebra k K') (π' : IdealSheaf k K') (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0)
    (hπ : π R = spanIn R {g}) (hR' : IsPoint R') (hd : Dominates R' (R.map i)) (hπ' : π' R' = spanIn R' {i g})
    (L : LogCoordinates R (π R)) (L' : LogCoordinates R' (π' R'))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K)
    (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K')
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTaylorTranslation L 1 τ) (hτ'0 : ∀ f, constantCoeff (τ' f) = f)
    (hτ'T : IsLogTaylorTranslation L' 1 τ') :
    ∃ c : (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) → MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K',
      (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f)) := by
  have hL := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties π R g hR hg hg0 hπ L τ hτ0 hτT
  have hig : i g ∈ R' := hd.1 ⟨g, hg, rfl⟩
  have hL' := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties π' R' (i g) hR' hig ((map_ne_zero i).mpr hg0) hπ' L' τ' hτ'0 hτ'T
  let c : (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) → MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K' :=
    Sum.elim (fun j => C (i (L.e j : K))⁻¹ * τ' (i (L.e j)) - 1)
      (Sum.elim (fun j => τ' (i (L.y j)) - C (i (L.y j))) (fun j => τ' (i (L.W j)) - C (i (L.W j))))
  have hne : ∀ j, i (L.e j : K) ≠ 0 := fun j => (map_ne_zero i).mpr (Units.ne_zero _)
  have hc0 : ∀ l, constantCoeff (c l) = 0 := by
    rintro (j | j | j)
    · simp only [c, Sum.elim_inl, map_sub, map_mul, constantCoeff_C, hτ'0, map_one]
      rw [inv_mul_cancel₀ (hne j), sub_self]
    · simp only [c, Sum.elim_inr, Sum.elim_inl, map_sub, constantCoeff_C, hτ'0, sub_self]
    · simp only [c, Sum.elim_inr, map_sub, constantCoeff_C, hτ'0, sub_self]
  have hcR : ∀ l, HasCoeffsIn (R' : Set K') (c l) := by
    rintro (j | j | j)
    · have hm := hL.mem (Sum.inl j)
      simp only [logCoordFlags, logCoords, Sum.elim_inl, if_true] at hm
      obtain ⟨m, hm, m', hm', hem⟩ := hm
      obtain ⟨u, hu, hu1, hum⟩ := hL'.scales (i m) (apply_mem_monomials i hd.1 hπ hπ' hm)
      obtain ⟨u', hu', hu'1, hum'⟩ := hL'.scales (i m') (apply_mem_monomials i hd.1 hπ hπ' hm')
      have hU1 : IsUnitIn R' (constantCoeff u') := by
        rw [hu'1]
        exact ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
      have hinv := hSA.coefIn_inv hu' hU1
      have ha0 : i m ≠ 0 := (map_ne_zero i).mpr hm.2.1
      have hb0 : i m' ≠ 0 := (map_ne_zero i).mpr hm'.2.1
      have he' : i (L.e j : K) = i m / i m' := by rw [hem, map_div₀]
      have key : τ' (i (L.e j : K)) * (C (i m') * u') = C (i m) * u := by
        rw [← hum', ← hum, ← map_mul, he', div_mul_cancel₀ _ hb0]
      have h1 : (C (i m')⁻¹ : MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K') * C (i m') = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
      have hP : C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u' = u := by
        calc C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u'
            = C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u' * (C (i m')⁻¹ * C (i m')) := by
              rw [h1, mul_one]
          _ = C (i (L.e j : K))⁻¹ * C (i m')⁻¹ * (τ' (i (L.e j : K)) * (C (i m') * u')) := by ring
          _ = C (i (L.e j : K))⁻¹ * C (i m')⁻¹ * (C (i m) * u) := by rw [key]
          _ = C ((i (L.e j : K))⁻¹ * (i m')⁻¹ * i m) * u := by simp only [map_mul]; ring
          _ = u := by
            rw [show (i (L.e j : K))⁻¹ * (i m')⁻¹ * i m = 1 by
              rw [he', inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_inv_cancel₀ hb0, one_mul,
                div_self ha0]]
            rw [map_one, one_mul]
      have hPe : C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) = u * u'⁻¹ := by
        calc C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K))
            = C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * (u' * u'⁻¹) := by rw [hinv.2, mul_one]
          _ = (C (i (L.e j : K))⁻¹ * τ' (i (L.e j : K)) * u') * u'⁻¹ := by ring
          _ = u * u'⁻¹ := by rw [hP]
      show HasCoeffsIn (R' : Set K') (C (i (L.e j : K))⁻¹ * τ' (i (L.e j)) - 1)
      rw [hPe]
      exact hasCoeffsIn_sub R' (hasCoeffsIn_mul R' hu hinv.1) (hasCoeffsIn_one R')
    · have hm := hL.mem (Sum.inr (Sum.inl j))
      simp only [logCoordFlags, logCoords, Sum.elim_inr, Sum.elim_inl] at hm
      have hy : i (L.y j) ∈ R' := hd.1 ⟨_, hm, rfl⟩
      exact hasCoeffsIn_sub R' (hL'.keeps _ hy) (hasCoeffsIn_C R' hy)
    · have hm := hL.mem (Sum.inr (Sum.inr j))
      simp only [logCoordFlags, logCoords, Sum.elim_inr] at hm
      have hy : i (L.W j) ∈ R' := hd.1 ⟨_, hm, rfl⟩
      exact hasCoeffsIn_sub R' (hL'.keeps _ hy) (hasCoeffsIn_C R' hy)
  refine ⟨c, fun l => ⟨hcR l, hc0 l⟩, ?_⟩
  let φ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K' :=
    τ'.comp (i.restrictScalars (⊥ : Subfield k))
  let φ₂ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K' :=
    (substAlgHomOfConstantCoeffZero (k := k) c hc0).comp ((mapAlgHom i _).comp τ)
  have hφ₂ : ∀ f, φ₂ f = subst c (mapCoeffs i (τ f)) := by
    intro f
    simp only [φ₂, AlgHom.comp_apply, substAlgHomOfConstantCoeffZero_apply, mapAlgHom_apply]
  have heq : φ₁ = φ₂ := by
    refine hPowerSeriesHomExt.uniq (logCoords L.e L.y L.W) φ₁ φ₂ hL.sep ?_ ?_
    · intro f
      simp only [φ₁, φ₂, AlgHom.comp_apply, AlgHom.restrictScalars_apply, constantCoeff_substAlgHomOfConstantCoeffZero,
        constantCoeff_mapAlgHom, hτ0, hτ'0]
    · rintro (j | j | j)
      · have hCa : (C (i (L.e j : K)) : MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K') *
            C (i (L.e j : K))⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (hne j), map_one]
        simp only [φ₁, φ₂, logCoords, Sum.elim_inl, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hτT.1 j,
          map_mul, map_add, map_one, mapAlgHom_C, mapAlgHom_X, substAlgHomOfConstantCoeffZero_C, substAlgHomOfConstantCoeffZero_X, c]
        linear_combination (-(τ' (i (L.e j : K)))) * hCa
      · simp only [φ₁, φ₂, logCoords, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, hτT.2.1 j, map_mul, map_add, map_one, mapAlgHom_C, mapAlgHom_X, substAlgHomOfConstantCoeffZero_C,
          substAlgHomOfConstantCoeffZero_X, c]
        ring
      · simp only [φ₁, φ₂, logCoords, Sum.elim_inr, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          hτT.2.2 j, map_mul, map_add, map_one, mapAlgHom_C, mapAlgHom_X, substAlgHomOfConstantCoeffZero_C, substAlgHomOfConstantCoeffZero_X, c]
        ring
  intro f
  rw [← hφ₂, ← heq]
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTaylorMapsSubstitution
