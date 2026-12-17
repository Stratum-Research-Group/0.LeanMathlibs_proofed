import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NagataRingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ContentFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing MvPowerSeries

namespace NoetherNormalizationComplete

theorem hasContentFactorization_field (K : Type*) [Field K] : HasContentFactorization K := by
  intro m f hf
  refine ⟨1, one_ne_zero, f, by simp, ?_⟩
  intro h
  apply hf
  ext d
  have := congrArg (coeff d) h
  rw [coeff_map, map_zero] at this
  rw [map_zero]
  exact (residue K).injective (by rw [this, map_zero])

theorem maximalIdeal_field (K : Type*) [Field K] : maximalIdeal K = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [Ideal.mem_bot]
  by_contra h
  exact (IsLocalRing.mem_maximalIdeal x).1 hx (isUnit_iff_ne_zero.2 h)

theorem isAdicComplete_field (K : Type*) [Field K] : IsAdicComplete (maximalIdeal K) K := by
  rw [maximalIdeal_field]; infer_instance

theorem hasContentFactorization_of_maximalIdeal_eq_span (p : ℕ) {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    [IsHausdorff (maximalIdeal O) O] (hmax : maximalIdeal O = Ideal.span {(p : O)}) (hp0 : (p : O) ≠ 0) :
    HasContentFactorization O := by
  intro m f hf
  classical
  have hex : ∃ k, ¬ ∀ d, (p : O) ^ k ∣ coeff d f := by
    obtain ⟨d, hd⟩ : ∃ d, coeff d f ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (MvPowerSeries.ext (fun d => by simpa using h d))
    by_contra h
    push Not at h
    apply hd
    refine IsHausdorff.haus' (I := maximalIdeal O) _ (fun k => ?_)
    rw [smodEq_pow_smul_top_iff, sub_zero, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h k d
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    exact Nat.find_spec hex (by intro d; rw [h, pow_zero]; exact one_dvd _)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero hk0
  have hpowDvd : ∀ d, (p : O) ^ k ∣ coeff d f := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at this
    exact this
  have hnot : ¬ ∀ d, (p : O) ^ (k + 1) ∣ coeff d f := hk ▸ Nat.find_spec hex
  choose q hq using hpowDvd
  let f' : MvPowerSeries (Fin m) O := fun d => q d
  have hf' : ∀ d, coeff d f' = q d := fun d => rfl
  refine ⟨(p : O) ^ k, pow_ne_zero _ hp0, f', ?_, ?_⟩
  · ext d; rw [coeff_C_mul, hf']; exact hq d
  · intro h
    apply hnot
    intro d
    have h1 := congrArg (coeff d) h
    rw [coeff_map, map_zero, residue_eq_zero_iff, hmax, Ideal.mem_span_singleton, hf'] at h1
    rw [hq d, pow_succ]
    exact mul_dvd_mul_left _ h1

end NoetherNormalizationComplete

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete in
theorem noetherNormalizationComplete : NoetherNormalizationComplete.{u} := by
  intro p _ κ _ O _ _ _ hO m D _ _ φ hφ
  have := hO.complete
  have hirr : Irreducible (p : O) := IsDiscreteValuationRing.irreducible_iff_uniformizer _ |>.2 hO.maxl
  have hp0 : (p : O) ≠ 0 := hirr.ne_zero
  have hCp : φ (C (p : O)) = (p : D) := by
    rw [show (C (p : O) : MvPowerSeries (Fin m) O) = (p : MvPowerSeries (Fin m) O) from map_natCast C p,
      map_natCast]
  constructor
  · intro hpD
    have hinj : Function.Injective (φ.comp C) := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hirr
      rw [RingHom.comp_apply, map_mul, map_mul, map_pow, map_pow, hCp] at hr
      rcases mul_eq_zero.1 hr with h | h
      · exact ((u.isUnit.map C).map φ).ne_zero h
      · exact hpD (pow_eq_zero_iff'.1 h).1
    exact exists_injective_finite_of_hasContentFactorization O (hasContentFactorization_of_maximalIdeal_eq_span p hO.maxl hp0) m D φ hφ hinj
  · intro hpD
    let π : MvPowerSeries (Fin m) O →+* MvPowerSeries (Fin m) (ResidueField O) := MvPowerSeries.map (residue O)
    have hπ : Function.Surjective π := by
      intro x
      refine ⟨fun d => (residue_surjective (coeff d x)).choose, ?_⟩
      ext d
      simp only [π, coeff_map]
      exact (residue_surjective (coeff d x)).choose_spec
    have hker : RingHom.ker π ≤ RingHom.ker φ := by
      intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      have hdiv : ∀ d, (p : O) ∣ coeff d x := by
        intro d
        have h1 := congrArg (coeff d) hx
        simp only [π, coeff_map, map_zero] at h1
        rw [residue_eq_zero_iff, hO.maxl, Ideal.mem_span_singleton] at h1
        exact h1
      choose q hq using hdiv
      let y : MvPowerSeries (Fin m) O := fun d => q d
      have hx' : x = C (p : O) * y := by
        ext d; rw [coeff_C_mul]; exact hq d
      rw [hx', map_mul, hCp, hpD, zero_mul]
    let φb := π.liftOfSurjective hπ ⟨φ, hker⟩
    have hφb : ∀ x, φb (π x) = φ x := fun x => RingHom.liftOfSurjective_comp_apply π hπ ⟨φ, hker⟩ x
    have hsurj : Function.Surjective φb := by
      intro d
      obtain ⟨x, rfl⟩ := hφ d
      exact ⟨π x, hφb x⟩
    have := isAdicComplete_field (ResidueField O)
    exact exists_injective_finite_of_hasContentFactorization (ResidueField O) (hasContentFactorization_field _) m D φb hsurj (φb.comp C).injective

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
