import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRingSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.UntiltPointFactorization
section
universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange {R F S : Type*} [CommRing R] [CommRing F] [CommRing S] (i : R →+* F)
    (hinj : Function.Injective i) (f : S →+* F) (hf : ∀ s, f s ∈ i.range) : S →+* R :=
  (RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), i.rangeRestrict_surjective⟩).symm.toRingHom.comp
    (f.codRestrict _ hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange_spec {R F S : Type*} [CommRing R] [CommRing F] [CommRing S] (i : R →+* F)
    (hinj : Function.Injective i) (f : S →+* F) (hf : ∀ s, f s ∈ i.range) (s : S) :
    i (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange i hinj f hf s) = f s := by
  set e := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  have h1 : e (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange i hinj f hf s) = f.codRestrict _ hf s := e.apply_symm_apply _
  have h2 := congrArg Subtype.val h1
  exact h2

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.isDomain_valuationRing (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  refine @NoZeroDivisors.to_isDomain O _ _ ⟨fun {a b} h => ?_⟩
  have := congrArg V.v h
  rw [map_mul, map_zero, mul_eq_zero] at this
  exact this.imp (V.eq_zero a) (V.eq_zero b)

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltPointFactorization_of_liftExists (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hLE : ∀ (n : ℕ) (S : Type u) [CommRing S], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLiftOfUntiltPoint V n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique V := by
  intro hAC n S S' B K L _ _ _ _ _ _ _ _ _ ξ _ _ C' Φ β ρ q VC hξ _ hVC hval hcomm hloc hFF hx hα hOne
    sg₁ sg₂ h1B h1q h2B h2q
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.isDomain_valuationRing V
  set i := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) with hi
  have hinj : Function.Injective i := IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hmem : ∀ (sg : L →ₐ[K] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ), (∀ b : B, sg (algebraMap B L b) ∈ VC) →
      ∀ s, ((sg : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ).comp ((algebraMap B L).comp β)) s ∈ i.range := by
    intro sg hsg s
    obtain ⟨y, hy⟩ := (hVC _).1 (hsg (β s))
    exact ⟨y, hy.symm⟩
  set η₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange i hinj _ (hmem sg₁ h1B) with hη₁
  set η₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange i hinj _ (hmem sg₂ h2B) with hη₂
  have hs₁ : ∀ s, i (η₁ s) = sg₁ (algebraMap B L (β s)) := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange_spec i hinj _ _ s
  have hs₂ : ∀ s, i (η₂ s) = sg₂ (algebraMap B L (β s)) := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.liftOfRange_spec i hinj _ _ s
  have hFFk : ∀ (sg : L →ₐ[K] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (η : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ), (∀ s, i (η s) = sg (algebraMap B L (β s))) →
      η (C'.equation p) = 0 := by
    intro sg η hs
    apply hinj
    rw [hs, hFF, map_zero, map_zero, map_zero]
  have hxk : ∀ (sg : L →ₐ[K] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (η : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ), (∀ s, i (η s) = sg (algebraMap B L (β s))) →
      ∀ l ∈ C'.xs, η (C'.coord l) ≠ 0 := by
    intro sg η hs l hl h0
    have h1 : sg (algebraMap B L (β (C'.coord l))) = 0 := by rw [← hs, h0, map_zero]
    have h2 : algebraMap B L (β (C'.coord l)) = 0 :=
      (sg : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ).injective (by rw [map_zero]; exact h1)
    exact hx l hl (hBL (by rw [h2, map_zero]))
  have hαk : ∀ (sg : L →ₐ[K] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (η : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ), (∀ s, i (η s) = sg (algebraMap B L (β s))) →
      (∀ b ∈ q, VC.valuation (sg (algebraMap B L b)) < 1) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η (∏ l, C'.coord l ^ C'.α l)) < 1 := by
    intro sg η hs hq'
    rw [← hval, hs]
    exact hq' _ hα
  obtain ⟨j₁, τ₁, hL₁, hmk₁, hsp₁⟩ :=
    hLE n S' hAC C' ξ η₁ hξ (hFFk sg₁ η₁ hs₁) (hxk sg₁ η₁ hs₁) (hαk sg₁ η₁ hs₁ h1q)
  obtain ⟨j₂, τ₂, hL₂, hmk₂, hsp₂⟩ :=
    hLE n S' hAC C' ξ η₂ hξ (hFFk sg₂ η₂ hs₂) (hxk sg₂ η₂ hs₂) (hαk sg₂ η₂ hs₂ h2q)
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ (C'.equation p)) := by
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.1 hsp₁).symm
    rw [← hu, mul_comm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul V u.isUnit hξ
  have hΦ : ∀ s : S, η₁ (Φ s) = η₂ (Φ s) := by
    intro s
    apply hinj
    rw [hs₁, hs₂, hcomm, AlgHom.commutes, AlgHom.commutes]
  have hmod : ∀ s : S, j₁ (Φ s) - j₂ (Φ s) ∈ Ideal.span {j₁ (C'.equation p)} := by
    intro s
    rw [hsp₁, ← Ideal.Quotient.eq, hmk₁, hmk₂]
    exact hΦ s
  have hall := hOne j₁ j₂ τ₁ τ₂ hL₁ hL₂ hD (hsp₂.trans hsp₁.symm) hmod
  have hS' : ∀ s', sg₁ (algebraMap B L (β s')) = sg₂ (algebraMap B L (β s')) := by
    intro s'
    have h := hall s'
    rw [hsp₁, ← Ideal.Quotient.eq, hmk₁, hmk₂] at h
    rw [← hs₁, ← hs₂, h]
  have hB : ∀ b : B, sg₁ (algebraMap B L b) = sg₂ (algebraMap B L b) := by
    intro b
    obtain ⟨y, m, hu, hb⟩ := hloc b
    have e₁ : sg₁ (algebraMap B L (β m)) * sg₁ (algebraMap B L b) = sg₁ (algebraMap B L (β y)) := by
      rw [← map_mul, ← map_mul, hb]
    have e₂ : sg₂ (algebraMap B L (β m)) * sg₂ (algebraMap B L b) = sg₂ (algebraMap B L (β y)) := by
      rw [← map_mul, ← map_mul, hb]
    have hu' : IsUnit (sg₁ (algebraMap B L (β m))) := (hu.map (algebraMap B L)).map sg₁
    apply hu'.mul_left_cancel
    rw [e₁, hS' m, e₂, hS' y]
  apply AlgHom.coe_ringHom_injective
  exact IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext hB)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.UntiltPointFactorization
