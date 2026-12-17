import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem presheaf_map_map_homOfLE {X : Scheme.{u}} {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op s) =
      X.presheaf.map (homOfLE (h2.trans h1)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem isLocalization_basicOpen_of_isCompact_of_isQuasiSeparated {X : Scheme.{u}} {O' O : X.Opens} (hc : IsCompact (O' : Set X))
    (hq : IsQuasiSeparated (O' : Set X)) (hO : IsAffineOpen O) (hle : O ≤ O') (f : Γ(X, O'))
    (hD : X.basicOpen f ≤ O) :
    (∀ c : Γ(X, O), ∃ (e : ℕ) (p : Γ(X, O')),
      X.presheaf.map (homOfLE hle).op p = (X.presheaf.map (homOfLE hle).op f) ^ e * c) ∧
    (∀ p : Γ(X, O'), X.presheaf.map (homOfLE hle).op p = 0 → ∃ m : ℕ, f ^ m * p = 0) := by
  set fO := X.presheaf.map (homOfLE hle).op f with hfO
  have hbO : X.basicOpen fO = X.basicOpen f := by
    rw [hfO, Scheme.basicOpen_res]
    exact inf_eq_right.mpr hD
  refine ⟨fun c => ?_, fun p hp => ?_⟩
  · have hloc := isLocalization_basicOpen_of_qcqs hc hq f
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f)
      (X.presheaf.map (homOfLE hD).op c)
    simp only [RingHom.algebraMap_toAlgebra, map_pow] at hy
    have hz : X.presheaf.map (homOfLE (X.basicOpen_le fO)).op
        (X.presheaf.map (homOfLE hle).op y - fO ^ n * c) = 0 := by
      rw [map_sub, map_mul, map_pow, presheaf_map_map_homOfLE, hfO, presheaf_map_map_homOfLE]
      have hD' : X.basicOpen fO ≤ X.basicOpen f := hbO.le
      have ey : X.presheaf.map (homOfLE ((X.basicOpen_le fO).trans hle)).op y =
          X.presheaf.map (homOfLE hD').op (X.presheaf.map (homOfLE (X.basicOpen_le f)).op y) := by
        rw [presheaf_map_map_homOfLE]
      have ef : X.presheaf.map (homOfLE ((X.basicOpen_le fO).trans hle)).op f =
          X.presheaf.map (homOfLE hD').op (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) := by
        rw [presheaf_map_map_homOfLE]
      have ec : X.presheaf.map (homOfLE (X.basicOpen_le fO)).op c =
          X.presheaf.map (homOfLE hD').op (X.presheaf.map (homOfLE hD).op c) := by
        rw [presheaf_map_map_homOfLE]
      rw [ey, ef, ec, ← map_pow, ← map_mul, ← hy, mul_comm, sub_self]
    obtain ⟨m, hm⟩ := exists_of_res_zero_of_qcqs (U := O) hO.isCompact hO.isQuasiSeparated
      (f := X.presheaf.map (homOfLE hle).op y - fO ^ n * c) (s := fO) hz
    refine ⟨m + n, f ^ m * y, ?_⟩
    rw [map_mul, map_pow, ← hfO, pow_add, mul_assoc]
    rw [mul_sub] at hm
    exact sub_eq_zero.mp hm
  · have hz : X.presheaf.map (homOfLE (X.basicOpen_le f)).op p = 0 := by
      rw [← presheaf_map_map_homOfLE hle hD, hp, map_zero]
    exact exists_of_res_zero_of_qcqs (U := O') hc hq hz

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
