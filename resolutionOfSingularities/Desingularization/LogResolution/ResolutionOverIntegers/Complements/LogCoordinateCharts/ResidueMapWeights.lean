import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ExtendedPiece
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1)) (T : K')

theorem exists_eq_algebraMap_mul_pow_of_mem_piece (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hT : T ∈ G'.pc (Fin.snoc 0 1)) (hT0 : T ≠ 0) (hadj : IntermediateField.adjoin K {T} = ⊤)
    {L : Fin (j + 1) → ℤ} {x : K'} (hx : x ∈ G'.pc L) :
    ∃ h ∈ G.pc (Fin.init L), x = algebraMap K K' h * T ^ L (Fin.last j) := by
  classical
  by_cases hx0 : x = 0
  · exact ⟨0, Submodule.zero_mem _, by simp [hx0]⟩
  have hmul := fun {x y : K'} (hx : x ∈ ⨆ w, extendedPiece G T w) (hy : y ∈ ⨆ w, extendedPiece G T w) =>
    mul_mem_iSup_of_mul_mem (extendedPiece G T) (mul_mem_extendedPiece G T hT0) hx hy
  have hx' : x ∈ IntermediateField.adjoin K {T} := by rw [hadj]; trivial
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := T) x).1 hx'
  have hs0 : aeval T s ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hrs
    exact hx0 hrs
  obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := exists_mul_aeval_mem_iSup_extendedPiece G T hT0 r
  obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := exists_mul_aeval_mem_iSup_extendedPiece G T hT0 s
  have hA1 : algebraMap K K' d₁ ≠ 0 := (_root_.map_ne_zero _).2 hd₁0
  have hA2 : algebraMap K K' d₂ ≠ 0 := (_root_.map_ne_zero _).2 hd₂0
  have ha := hmul (algebraMap_mem_iSup_extendedPiece G T hd₂) h₁
  have hb := hmul (algebraMap_mem_iSup_extendedPiece G T hd₁) h₂
  have hab : x * (algebraMap K K' d₁ * (algebraMap K K' d₂ * aeval T s)) =
      algebraMap K K' d₂ * (algebraMap K K' d₁ * aeval T r) := by
    rw [hrs]; field_simp
  obtain ⟨f, hf, hfb, hfw⟩ := exists_decomposition_mul_mem_of_mul_eq G' (extendedPiece G T) (extendedPiece_le_piece G G' T hK hT) hx ha hb hab
  have hb0 : algebraMap K K' d₁ * (algebraMap K K' d₂ * aeval T s) ≠ 0 :=
    mul_ne_zero hA1 (mul_ne_zero hA2 hs0)
  obtain ⟨m, hm⟩ : ∃ m, f m ≠ 0 := by
    by_contra hall
    push Not at hall
    have : f = 0 := Finsupp.ext hall
    rw [this, Finsupp.sum_zero_index] at hfb
    exact hb0 hfb.symm
  obtain ⟨h2, hh2, e2⟩ := (mem_extendedPiece G T).1 (hf m)
  obtain ⟨h1, hh1, e1⟩ := (mem_extendedPiece G T).1 (hfw m)
  have h20 : h2 ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at e2
    exact hm e2.symm
  have hA : algebraMap K K' h2 ≠ 0 := (_root_.map_ne_zero _).2 h20
  have hU : T ^ m (Fin.last j) ≠ 0 := zpow_ne_zero _ hT0
  refine ⟨h1 * h2⁻¹, ?_, ?_⟩
  · have := G.mul _ _ _ _ hh1 (G.inv _ _ hh2)
    convert this using 2
    ext i; simp [Fin.init]
  · have key : x * (algebraMap K K' h2 * T ^ m (Fin.last j)) =
        algebraMap K K' h1 * (T ^ m (Fin.last j) * T ^ L (Fin.last j)) := by
      rw [e2, ← zpow_add₀ hT0, ← Pi.add_apply, e1]
    have : (x * algebraMap K K' h2 - algebraMap K K' h1 * T ^ L (Fin.last j)) *
        T ^ m (Fin.last j) = 0 := by
      linear_combination key
    have h3 := (mul_eq_zero.1 this).resolve_right hU
    rw [map_mul, map_inv₀]
    field_simp
    linear_combination h3

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
