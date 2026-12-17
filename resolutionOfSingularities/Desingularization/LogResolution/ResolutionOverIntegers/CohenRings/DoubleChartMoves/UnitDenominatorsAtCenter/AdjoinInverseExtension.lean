import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.AdjoinInverseLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

theorem isLocalizationAway_adjoinInverse {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (A : Subalgebra Λ K) (h : K) (hA : h ∈ A)
    (h0 : h ≠ 0) :
    @IsLocalization.Away A _ (⟨h, hA⟩ : A) (adjoinInverse A h) _
      (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.le_adjoinInverse A h)).toRingHom.toAlgebra := by
  let _ := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.le_adjoinInverse A h)).toRingHom.toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := hy
    change IsUnit (algebraMap A (adjoinInverse A h) ((⟨h, hA⟩ : A) ^ n))
    rw [map_pow]
    refine IsUnit.pow n ?_
    refine IsUnit.of_mul_eq_one (⟨h⁻¹, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.inv_mem_adjoinInverse A h⟩ : adjoinInverse A h) ?_
    apply Subtype.ext
    change h * h⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · intro z
    obtain ⟨n, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.exists_pow_mul_mem_of_mem_adjoinInverse hA h0 z.2
    refine ⟨(⟨h ^ n * (z : K), hn⟩, ⟨(⟨h, hA⟩ : A) ^ n, n, rfl⟩), ?_⟩
    apply Subtype.ext
    change (z : K) * h ^ n = h ^ n * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun w : adjoinInverse A h => (w : K)) hxy
    simp [Subtype.ext this]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.AdjoinInverseLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_ringHom_adjoinInverse_of_isUnit : ∀ (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (A B : Subalgebra Λ K), A ≤ B → ∀ h ∈ A,
    ∀ φ' : B →+* O, (∀ hB : h ∈ B, IsUnit (φ' ⟨h, hB⟩)) → ∃ φ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A h →+* O,
      ∀ (a : A) (x : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A h) (y : B), (x : K) = a → (y : K) = a → φ x = φ' y := by
  intro Λ K _ _ _ A B hAB h hA φ' hu
  by_cases h0 : h = 0
  · have hO : Subsingleton O := by
      have := hu (hAB hA)
      have e : φ' ⟨h, hAB hA⟩ = 0 := by
        have : (⟨h, hAB hA⟩ : B) = 0 := Subtype.ext h0
        rw [this, map_zero]
      rw [e] at this
      exact (isUnit_zero_iff.mp this) |> subsingleton_of_zero_eq_one
    let f0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A h →+* O :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _ }
    exact ⟨f0, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · let _ := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.le_adjoinInverse A h)).toRingHom.toAlgebra
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.AdjoinInverseLocalization.isLocalizationAway_adjoinInverse A h hA h0
    let g : A →+* O := φ'.comp (Subalgebra.inclusion hAB).toRingHom
    have hg : IsUnit (g ⟨h, hA⟩) := hu (hAB hA)
    refine ⟨IsLocalization.Away.lift (⟨h, hA⟩ : A) hg, fun a x y hx hy => ?_⟩
    have ex : x = algebraMap A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.adjoinInverse A h) a := Subtype.ext hx
    have ey : y = Subalgebra.inclusion hAB a := Subtype.ext hy
    rw [ex, IsLocalization.Away.lift_eq, ey]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension
