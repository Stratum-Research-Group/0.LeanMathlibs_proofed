import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
import Desingularization.LogResolution.StableChartRefinement.TranslationFromCoordinates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_mono {F F' : IntermediateField k Ω} (h : F' ≤ F) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val a r) : IsGaussTuple (normValuation Ω) F'.val a r := by
  refine ⟨hG.1, fun p d => ?_⟩
  have h2 := hG.2 (MvPolynomial.map (inclusion h).toRingHom p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
  exact h2

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ centerSubalgebra (normValuation Ω) B := fun f hf =>
  ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem algebraicIndependent_of_isGaussTuple {R : Type*} [CommRing R] [Algebra R Ω] (L : IntermediateField k Ω)
    (hR : ∀ z : R, algebraMap R Ω z ∈ L) (hinj : Function.Injective (algebraMap R Ω)) {n : ℕ}
    {x : Fin n → Ω} {r : Fin n → ℝ≥0} (h : IsGaussTuple (normValuation Ω) L.val x r) (hr : ∀ i, 0 < r i) :
    AlgebraicIndependent R x := by
  rw [algebraicIndependent_iff]
  intro p hp
  let φ : R →+* L := (algebraMap R Ω).codRestrict L.toSubring hR
  have hev : MvPolynomial.eval₂ (L.val : L →+* Ω) x (p.map φ) = 0 := by
    rw [MvPolynomial.eval₂_map]
    exact hp
  ext d
  have h1 := h.2 (p.map φ) d
  rw [hev, map_zero] at h1
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have h2 : normValuation Ω (L.val ((p.map φ).coeff d)) = 0 :=
    le_antisymm (by
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 hc) hpos))) bot_le
  rw [Valuation.zero_iff, MvPolynomial.coeff_map] at h2
  have h3 : algebraMap R Ω (p.coeff d) = 0 := h2
  rw [MvPolynomial.coeff_zero_apply]
  exact hinj (by rw [h3, map_zero])

theorem movedGround_val_eq_self {κ : Subfield Ω} {K : IntermediateField k Ω} (h : ∀ c ∈ κ, c ∈ K) :
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κ K.val = κ := by
  ext x
  simp only [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround, Subfield.mem_map, Subfield.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, h x hx⟩, hx, rfl⟩

theorem hasLocalMonomialization_of_hasLocalMonomializationAtThick {κ : Subfield Ω} {K₀ : IntermediateField k Ω} (hκ : ∀ c ∈ κ, c ∈ K₀)
    (hF : IsFull (normValuation Ω) K₀) (h : HasLocalMonomializationAtThick κ (normValuation Ω) K₀) : HasLocalMonomialization κ (normValuation Ω) K₀ := by
  have := h K₀.val (by rw [IntermediateField.fieldRange_val]; exact hF)
  rwa [IntermediateField.fieldRange_val, movedGround_val_eq_self hκ] at this

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
