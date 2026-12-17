import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyOnHenselization
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

theorem algHom_apply_eq_of_mem_adjoin {E F : Type*} [Field E] [Field F] [Algebra k E] [Algebra k F]
    {s : Set E} (j j' : E →ₐ[k] F) (h : ∀ x ∈ s, j x = j' x) {x : E} (hx : x ∈ adjoin k s) :
    j x = j' x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem exists_mul_character_of_isSemiInvariant (E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hE : (E : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a)) (hKE : adjoinTuple K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (Φ : AutomorphismFamily κg K a) {f : K} (hs : Φ.IsSemiInvariant (f : Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ a' Q',
      (familyOnHenselization E hE hKE hd hG Φ).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a' := by
  classical
  obtain ⟨c, hc, hgc⟩ := hs
  have hcE : c ∈ E := hKE ((le_sup_right : adjoin k (range a) ≤ adjoinTuple K a) hc)
  set cE : E := ⟨c, hcE⟩
  set aE : Fin N → E := fun i => ⟨a i, tuple_mem_of_adjoinTuple_le hKE i⟩
  have hcA : cE ∈ adjoin k (range aE) := by
    have h1 : adjoin k (range a) ≤ (adjoin k (range aE)).map E.val := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨aE i, subset_adjoin k _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := h1 hc
    have : y = cE := Subtype.ext e
    rwa [← this]
  refine ⟨fun a' => if h : ∃ j : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ i, j (aE i) = a' i then h.choose cE else 0,
    fun Q _ a' Q' hm => ?_⟩
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hm
  have hex : ∃ j : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ i, j (aE i) = a' i := ⟨j, hj3⟩
  show Q' f = Q f * (if h : ∃ j : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ i, j (aE i) = a' i then h.choose cE else 0)
  rw [dif_pos hex, hj4]
  have e1 : ((if true then (familyOnHenselization E hE hKE hd hG Φ).Φ else (familyOnHenselization E hE hKE hd hG Φ).Φ.symm)
      ((familyOnHenselization E hE hKE hd hG Φ).ι f)) = (familyOnHenselization E hE hKE hd hG Φ).ι f * cE :=
    Subtype.ext hgc
  rw [e1, map_mul, hj2]
  congr 1
  exact algHom_apply_eq_of_mem_adjoin j hex.choose (by
    rintro _ ⟨i, rfl⟩; exact (hj3 i).trans (hex.choose_spec i).symm) hcA

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
