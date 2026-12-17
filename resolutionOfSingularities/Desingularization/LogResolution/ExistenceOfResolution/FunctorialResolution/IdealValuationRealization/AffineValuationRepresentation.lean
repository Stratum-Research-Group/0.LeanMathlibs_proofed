import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineRecovery
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.GlobalExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.IdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationOfRecovery
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineValuationRepresentation
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData NNReal

universe u

section

variable {X : Scheme.{u}} {φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.SchemeCoordinateIndex X → ℝ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_affine_valuation_representing [CompactSpace X] [QuasiSeparatedSpace X] (hN : ∀ V : X.affineOpens, IsNoetherianRing Γ(X, V))
    (hφ : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates X) (htop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ = 1) (hbot : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊥ = 0) :
    ∃ (U : X.affineOpens) (w : Valuation Γ(X, U) ℝ≥0), (∀ a, w a ≤ 1) ∧
      ∀ (J : X.IdealSheafData) (M : ℕ),
        φ (J, M) = -Real.log (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J) (Real.exp (-(M : ℝ)))) := by
  obtain ⟨U, hU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_affine_with_idealNorm_complement_one hφ htop hbot
  choose ext hext using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_idealSheaf_extending (X := X) U
  have km : ∀ {A B : X.IdealSheafData}, A.ideal U ≤ B.ideal U → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ B :=
    fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_of_le_on_affine hN hφ htop hU h
  have nu_eq : ∀ {A B : X.IdealSheafData}, A.ideal U = B.ideal U → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ A = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ B :=
    fun h => le_antisymm (km h.le) (km h.ge)
  let w : Valuation Γ(X, U) ℝ≥0 :=
    { toFun := fun f => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _⟩
      map_zero' := by
        apply Subtype.ext
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {0})) = (0 : ℝ)
        rw [← hbot]; apply nu_eq; rw [hext, Ideal.span_singleton_eq_bot.2 rfl]; rfl
      map_one' := by
        apply Subtype.ext
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {1})) = (1 : ℝ)
        rw [← htop]; apply nu_eq; rw [hext, Ideal.span_singleton_one]; rfl
      map_mul' := fun f g => by
        apply Subtype.ext
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f * g})) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f})) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {g}))
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mul hφ]; apply nu_eq
        show _ = (ext _).ideal U * (ext _).ideal U
        rw [hext, hext, hext, Ideal.span_singleton_mul_span_singleton]
      map_add_le_max' := fun f g => by
        have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f + g})) ≤
            max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f}))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {g}))) := by
          rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_sup hφ]; apply km
          show _ ≤ (ext _).ideal U ⊔ (ext _).ideal U
          rw [hext, hext, hext, Ideal.span_singleton_le_iff_mem]
          exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self f) (Ideal.mem_span_singleton_self g)
        rcases le_max_iff.1 hr with h | h
        · exact le_max_of_le_left (show (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f + g})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _⟩ : ℝ≥0) ≤
            ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _⟩ from h)
        · exact le_max_of_le_right (show (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f + g})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _⟩ : ℝ≥0) ≤
            ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {g})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _⟩ from h) }
  have hw : ∀ f, (w f : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {f})) := fun f => rfl
  have hw1 : ∀ a, w a ≤ 1 := fun a => by
    rw [← NNReal.coe_le_coe, hw, NNReal.coe_one]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_one hφ _
  have hnJ : ∀ J : X.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J := by
    intro J
    have hbdd : BddAbove ((fun a => (w a : ℝ)) '' (J.ideal U : Set Γ(X, U))) :=
      ⟨1, by rintro _ ⟨a, -, rfl⟩; show (w a : ℝ) ≤ 1; rw [hw]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_le_one hφ _⟩
    have hle_w : ∀ g ∈ J.ideal U, (w g : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J := fun g hg => by
      rw [hw]; apply km; rw [hext]; exact (Ideal.span_singleton_le_iff_mem _).2 hg
    apply le_antisymm
    · exact csSup_le ⟨_, 0, (J.ideal U).zero_mem, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact hle_w g hg)
    · have hfin : ∀ s : Finset Γ(X, U), (↑s : Set Γ(X, U)) ⊆ J.ideal U →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span ↑s)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w J := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.coe_empty, Ideal.span_empty]
          calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext ⊥) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊥ := nu_eq (by rw [hext]; rfl)
            _ = 0 := hbot
            _ ≤ _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affineNorm_nonneg U w hw1 J
        | insert g s _ ih =>
          intro hs
          have hgJ : g ∈ J.ideal U := hs (by simp)
          have hsJ : (↑s : Set Γ(X, U)) ⊆ J.ideal U := fun x hx => hs (by simp [hx])
          calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span ↑(insert g s)))
              ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span {g}) ⊔ ext (Ideal.span ↑s)) := by
                apply km
                show _ ≤ (ext _).ideal U ⊔ (ext _).ideal U
                rw [hext, hext, hext, Finset.coe_insert, Ideal.span_insert]
            _ = max (w g : ℝ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span ↑s))) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_sup hφ, hw]
            _ ≤ _ := max_le (le_csSup hbdd ⟨g, hgJ, rfl⟩) (ih hsJ)
      have := hN U
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian (J.ideal U)
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (J.ideal U)) := nu_eq (hext _).symm
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (ext (Ideal.span ↑s)) := by rw [← hs]
        _ ≤ _ := hfin s (by rw [← hs]; exact Ideal.subset_span)
  exact ⟨U, w, hw1, fun J M => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.truncatedValue_eq_neg_log hφ, hnJ]⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineValuationRepresentation
