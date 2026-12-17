import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisAdjoinVariable
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisReindex
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable (p : ℕ) [hp : Fact p.Prime]

universe u

theorem hasPDegree_adjoin_transcendental {K M : Type u} [Field K] [Field M] [CharP K p] [CharP M p] [Algebra K M] (x : M)
    (hx : Transcendental K x) (e : ℕ) (h : HasPDegree p K e) :
    HasPDegree p (IntermediateField.adjoin K ({x} : Set M)) (e + 1) := by
  obtain ⟨t, ht⟩ := h
  set E := IntermediateField.adjoin K ({x} : Set M)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  let φ : Polynomial K →+* E := (Polynomial.aeval y).toRingHom
  have hcoe : ∀ r : Polynomial K, ((φ r : E) : M) = Polynomial.aeval x r := fun r =>
    (Polynomial.aeval_algHom_apply E.val y r).symm
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have : Polynomial.aeval x r = 0 := by rw [← hcoe, hr]; rfl
    by_contra hne
    exact hx ⟨r, hne, this⟩
  have hsurj : ∀ z : E, ∃ a b, φ b ≠ 0 ∧ z = φ a / φ b := by
    intro z
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff K (z : M)).1 z.2
    by_cases hs : Polynomial.aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply Subtype.ext
      rw [hz, hs, div_zero]; simp
    · refine ⟨r, s, fun h0 => hs (by rw [← hcoe, h0]; rfl), ?_⟩
      apply Subtype.ext
      rw [hz, IntermediateField.coe_div, hcoe, hcoe]
  have hb := isPBasis_comp_of_injective_of_div_surjective p (xConsC t) (isPBasis_xConsC p t ht) φ hinj hsurj
  exact ⟨_, isPBasis_comp_equiv p _ (finSuccEquiv e) hb⟩

end Desingularization.LogResolution.PBasisDegree.PDegree
