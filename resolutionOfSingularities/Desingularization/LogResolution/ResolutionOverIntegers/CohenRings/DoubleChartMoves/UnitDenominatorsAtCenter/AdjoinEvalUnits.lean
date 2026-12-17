import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GaussContentFractions

variable {Λ K Kh : Type*} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]

theorem exists_eval₂_eq_of_mem_adjoin (ι : K →ₐ[Λ] Kh) (A : Subalgebra Λ K) {ν : Type} (v : ν → Kh) {y : Kh}
    (hy : y ∈ Algebra.adjoin Λ ((ι '' (A : Set K)) ∪ Set.range v)) :
    ∃ P : MvPolynomial ν A, MvPolynomial.eval₂ (ι.toRingHom.comp A.val.toRingHom) v P = y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨a, ha⟩, by simp⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap Λ A r), ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P * Q, by simp⟩

theorem exists_mul_mem_of_mem_adjoin {S : Set Kh} (B : Subalgebra Λ Kh) (D : Submonoid Kh) (hD : ∀ d ∈ D, d ∈ B)
    (hS : ∀ s ∈ S, ∃ d ∈ D, s * d ∈ B) {r : Kh} (hr : r ∈ Algebra.adjoin Λ S) : ∃ d ∈ D, r * d ∈ B := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨1, D.one_mem, by simp [B.algebraMap_mem r]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hxd⟩ := hx
    obtain ⟨e, he, hye⟩ := hy
    refine ⟨d * e, D.mul_mem hd he, ?_⟩
    have h : (x + y) * (d * e) = (x * d) * e + (y * e) * d := by ring
    rw [h]
    exact B.add_mem (B.mul_mem hxd (hD e he)) (B.mul_mem hye (hD d hd))
  | mul x y _ _ hx hy =>
    obtain ⟨d, hd, hxd⟩ := hx
    obtain ⟨e, he, hye⟩ := hy
    refine ⟨d * e, D.mul_mem hd he, ?_⟩
    have h : (x * y) * (d * e) = (x * d) * (y * e) := by ring
    rw [h]
    exact B.mul_mem hxd hye

def unitsInterSubmonoid (B R : Subalgebra Λ Kh) : Submonoid Kh where
  carrier := {y | y ∈ B ∧ ∃ h : y ∈ R, IsUnit (⟨y, h⟩ : R)}
  mul_mem' := by
    rintro a b ⟨haB, haR, ha⟩ ⟨hbB, hbR, hb⟩
    exact ⟨B.mul_mem haB hbB, R.mul_mem haR hbR, by
      have : (⟨a * b, R.mul_mem haR hbR⟩ : R) = ⟨a, haR⟩ * ⟨b, hbR⟩ := rfl
      rw [this]; exact ha.mul hb⟩
  one_mem' := ⟨B.one_mem, R.one_mem, by
      have : (⟨1, R.one_mem⟩ : R) = 1 := rfl
      rw [this]; exact isUnit_one⟩

theorem isUnit_of_inv_mem (R : Subalgebra Λ Kh) {y : Kh} (hy : y ∈ R) (hy' : y⁻¹ ∈ R) (h0 : y ≠ 0) :
    IsUnit (⟨y, hy⟩ : R) :=
  isUnit_iff_exists_inv.mpr ⟨⟨y⁻¹, hy'⟩, Subtype.ext (by simp [h0])⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GaussContentFractions
