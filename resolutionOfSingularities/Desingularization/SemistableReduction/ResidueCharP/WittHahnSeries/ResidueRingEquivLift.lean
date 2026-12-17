import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TranscendenceBasisRingEquiv
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.IsometricEmbeddingOfSection
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

attribute [local instance] valuationResidueField

set_option maxHeartbeats 850000 in
theorem exists_ringEquiv_comp_residue_eq_of_isAlgebraic {F L k κ : Type u} [Field F] [Field L] [Algebra F L] [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (w : Valuation L ℝ≥0) (res₁ res₂ : w.integer →+* κ)
    (hk1 : ∀ x : w.integer, w (x : L) < 1 → res₁ x = 0) (hk2 : ∀ x : w.integer, w (x : L) < 1 → res₂ x = 0)
    (ha : ∀ a : k, ∃ (γ : F) (h : w (algebraMap F L γ) ≤ 1), res₁ ⟨algebraMap F L γ, h⟩ = algebraMap k κ a)
    (hb : ∀ (γ : F) (h : w (algebraMap F L γ) ≤ 1), ∃ a : k, res₁ ⟨algebraMap F L γ, h⟩ = algebraMap k κ a)
    (hc : ∀ (γ : F) (h : w (algebraMap F L γ) ≤ 1), res₂ ⟨algebraMap F L γ, h⟩ = res₁ ⟨algebraMap F L γ, h⟩)
    (T : Finset L) (hT1 : ∀ τ ∈ T, w τ ≤ 1)
    (hT : ∀ u : L, w u ≤ 1 → ∃ Q : Polynomial L,
      (∀ i, Q.coeff i ∈ Subring.closure ({x : L | (∃ γ : F, algebraMap F L γ = x) ∧ w x ≤ 1} ∪ (T : Set L))) ∧
      (∃ i, w (Q.coeff i) = 1) ∧ w (Q.eval u) < 1)
    (hκ : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k a) :
    ∃ τ : κ ≃+* κ, ∀ x : w.integer, τ (res₁ x) = res₂ x := by
  classical
  let r₁ : (w.integer ⧸ valuationMaximalIdeal w) →+* κ := Ideal.Quotient.lift _ res₁ (fun x hx => hk1 x hx)
  let r₂ : (w.integer ⧸ valuationMaximalIdeal w) →+* κ := Ideal.Quotient.lift _ res₂ (fun x hx => hk2 x hx)
  have hinj : Function.Injective r₁ := r₁.injective
  have hle : ∀ a : k, ∃ y, r₁ y = algebraMap k κ a := fun a => by
    obtain ⟨γ, h, h1⟩ := ha a
    exact ⟨Ideal.Quotient.mk _ ⟨_, h⟩, h1⟩
  choose φ₀ hφ₀ using hle
  let φ : k →+* (w.integer ⧸ valuationMaximalIdeal w) :=
    { toFun := φ₀
      map_one' := hinj (by rw [hφ₀, map_one (algebraMap k κ), map_one r₁])
      map_mul' := fun a b => hinj (by rw [hφ₀, map_mul (algebraMap k κ), map_mul r₁, hφ₀, hφ₀])
      map_zero' := hinj (by rw [hφ₀, map_zero (algebraMap k κ), map_zero r₁])
      map_add' := fun a b => hinj (by rw [hφ₀, map_add (algebraMap k κ), map_add r₁, hφ₀, hφ₀]) }
  let algkR : Algebra k (w.integer ⧸ valuationMaximalIdeal w) := φ.toAlgebra
  have h₁ : ∀ a : k, r₁ (algebraMap k (w.integer ⧸ valuationMaximalIdeal w) a) = algebraMap k κ a := fun a => hφ₀ a
  have hmk : ∀ (γ : F) (h : w (algebraMap F L γ) ≤ 1), ∃ a : k,
      algebraMap k (w.integer ⧸ valuationMaximalIdeal w) a = Ideal.Quotient.mk _ (⟨algebraMap F L γ, h⟩ : w.integer) := fun γ h => by
    obtain ⟨a, h1⟩ := hb γ h
    exact ⟨a, hinj (by rw [h₁]; exact h1.symm)⟩
  have h₂ : ∀ a : k, r₂ (algebraMap k (w.integer ⧸ valuationMaximalIdeal w) a) = algebraMap k κ a := fun a => by
    obtain ⟨γ, h, h1⟩ := ha a
    have h3 : algebraMap k (w.integer ⧸ valuationMaximalIdeal w) a = Ideal.Quotient.mk _ (⟨algebraMap F L γ, h⟩ : w.integer) :=
      hinj (by rw [h₁]; exact h1.symm)
    rw [h3]
    exact (hc γ h).trans h1
  let T' : Finset (w.integer ⧸ valuationMaximalIdeal w) :=
    T.attach.image fun τ => Ideal.Quotient.mk _ (⟨τ.1, hT1 τ.1 τ.2⟩ : w.integer)
  let res : w.integer →+* (w.integer ⧸ valuationMaximalIdeal w) := Ideal.Quotient.mk _
  have hres (u : w.integer) : res u = 0 ↔ w (u : L) < 1 :=
    Ideal.Quotient.eq_zero_iff_mem
  have hT' (τ : L) (hτ : τ ∈ T) : res ⟨τ, hT1 τ hτ⟩ ∈ T' :=
    Finset.mem_image.2 ⟨⟨τ, hτ⟩, Finset.mem_attach _ _, rfl⟩
  have hAlg : Algebra.IsAlgebraic (Algebra.adjoin k (T' : Set (w.integer ⧸ valuationMaximalIdeal w))) (w.integer ⧸ valuationMaximalIdeal w) := by
    constructor
    intro y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨Q, hQc, hQ1, hQu⟩ := hT u u.2
    exact isAlgebraic_residue_adjoin_of_polynomial
      (F := F) (L := L) (k := k) (k' := w.integer ⧸ valuationMaximalIdeal w)
      w res hres hmk T hT1 T' hT' u Q hQc hQ1 hQu
  obtain ⟨τ, hτ⟩ := exists_ringAut_comp_eq_of_isAlgebraic r₁ r₂ h₁ h₂ T' hAlg hκ
  exact ⟨τ, fun x => hτ (Ideal.Quotient.mk _ x)⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
