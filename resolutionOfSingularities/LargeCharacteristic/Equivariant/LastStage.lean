import LargeCharacteristic.Equivariant.Dictionary
import LargeCharacteristic.BlowUp.LastStage

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Equivariant

theorem exists_blowUp_of_isLast_centre {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hX : ResolutionHypotheses d f) (I : X.IdealSheafData)
    (U₀ : X.Opens)
    (hU₀ : ∀ x, x ∈ U₀ ↔ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ I.support)
    (st : Stage X) (hst : st.IsLast (U₀ : Set X) I) :
    ∃ (c : ℕ) (W : Scheme.{u}) (π : W ⟶ X),
      IsBlowUp (st.J (c • st.lam)) π ∧ (∀ x ∈ U₀, x ∉ (st.J (c • st.lam)).support) ∧
      IsRegularScheme W ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w) ∧
        ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (S : Finset (Fin m)),
          Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
          ringKrullDim (W.presheaf.stalk w) = (m : WithBot ℕ∞) ∧
          ∀ (w' : W) (h : w' ⤳ w),
            (w' ∈ π ⁻¹ᵁ U₀ ↔ IsUnit ((W.presheaf.stalkSpecializes h).hom (∏ i ∈ S, z i)))) ∧
      IsEffectiveCartier (inverseImageIdeal I π) := by
  obtain ⟨c, hc1, hc⟩ := BlowUp.Stage.exists_pow_eq f hX st fun U => (hst.1 U).1
  obtain ⟨W, π, hπ⟩ := BlowUp.exists_isBlowUp (st.J (c • st.lam))
  have hc' : ∀ U : X.affineOpens, ∀ n : ℕ, 1 ≤ n →
      (st.affine U).J ((n * c) • (st.affine U).lam) =
        (st.affine U).J (c • (st.affine U).lam) ^ n := fun U n hn => by
    change (st.J ((n * c) • st.lam)).ideal U = (st.J (c • st.lam)).ideal U ^ n
    rw [hc n hn, Scheme.IdealSheafData.ideal_pow]
    rfl
  obtain ⟨hreg, hsnc⟩ := BlowUp.regular_snc_of_charts hπ U₀ fun U g P hP => by
    have := BlowUp.isNoetherianRing_of_resolutionHypotheses f hX U
    obtain ⟨h1, h2, h3, h4, h6, h7, -⟩ := hst.1 U
    exact BlowUp.AffineStage.chart_regular_snc (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 (hst.2 U)
      (fun x _ => BlowUp.mem_primesIn_iff I U₀ hU₀ U x) c hc1 (hc' U) g.2 P (hP := hP)
  refine ⟨c, W, π, hπ,
    BlowUp.Stage.not_mem_support_of_S4 st U₀ (fun U => (hst.1 U).2.2.2.1) _, hreg, hsnc,
    BlowUp.isEffectiveCartier_of_charts hπ I fun U g P hP => ?_⟩
  have := BlowUp.isNoetherianRing_of_resolutionHypotheses f hX U
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst.1 U
  exact BlowUp.AffineStage.chart_principal (st.affine U) h1 h2 h3 _ h4 h6 (I.ideal U) h7 h8 (hst.2 U)
    c hc1 (hc' U) g.2 P (hP := hP)

end LargeCharacteristic.Equivariant

end
