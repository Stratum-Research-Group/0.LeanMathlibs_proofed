import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.BlowupChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.RankComparison
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.FieldGenerators
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

theorem blowupChart_regular {p : ℕ} {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hp0 : w (p : Ω) ≠ 0)
    (hp1 : w (p : Ω) < 1) {Ωf : Type u} [Field Ωf] {wf : Valuation Ωf ℝ≥0} {sh : Ωf →*₀ Ω} {kf : Subfield Ωf}
    (T : SharpEstimate p w wf sh) (Gr : GroundField w sh k kf) {K : IntermediateField k Ω} (hK : IsValuedFunctionFieldOverGround k (restrict w K))
    {Lf : IntermediateField kf Ωf} (Cf : MonomialChart wf Lf) {θf : Ωf} {Gf : Polynomial Ωf} (hstd : IsStandard wf Cf θf Gf)
    {n : ℕ} (e : Fin n ≃ Cf.Index) (τ₂ : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K) (hτ₂ : ∀ j, IsNearWithinTwo p w sh (τ₂ j : Ω) (tauConstant wf Cf (e j)))
    {E : ℝ≥0} (hgood : IsGoodBasis w E K τ₂)
    (hbig : ∀ δ : ℝ≥0, δ ^ 4 = w (p : Ω) → δ < wf (algebraMap kf Ωf Cf.π))
    (hr : rationalRank kf (restrict wf Lf) = rationalRank k (restrict w K))
    (hs : residueTranscendenceDegree kf (restrict wf Lf) = residueTranscendenceDegree k (restrict w K))
    (θt : Ω) (hθt : θt ∈ K) (hθtN : IsNearWithinTwo p w sh θt θf) :
    ∃ (θ : Ω) (K' : IntermediateField k Ω) (π : k) (x0 : Ω) (_ : MonomialChart w K'),
      StandardCoordinateModel p w wf sh K K' Cf e τ₂ θ π x0 := by
  classical
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hw : trivialValuation k Ω w := Or.inr hG
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  obtain ⟨δ, θ, π, x0, G, hδ4, hδ1, hN, hxw, hπ0, hπ1, hprod, hx01, hx0K, hpi, hGm, hGB, hθ0, hdθ, hGdeg, hGN4,
    hθN4, hθh⟩ := blowupChart_coordinates hG hp0 hp1 T Gr Cf hstd e τ₂ hτ₂ hbig θt hθt hθtN
  have hδ21 : δ ^ 2 < 1 := pow_lt_one₀ zero_le hδ1 two_ne_zero
  have hpδ2 : w (p : Ω) ≤ δ ^ 2 := by
    rw [← hδ4]
    calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      _ ≤ δ ^ 2 * 1 := mul_le_mul' le_rfl hδ21.le
      _ = δ ^ 2 := mul_one _
  set τ : Fin n → Ω := fun j => (τ₂ j : Ω) with hτ
  set K' : IntermediateField k Ω := adjoin k (Set.range τ ∪ {θ}) with hK'
  obtain ⟨E', hE'⟩ := (hB K).1
  have hKE : K ≤ E' := fun b hb => by rw [← SetLike.mem_coe, hE']; exact (hB K).2.1 hb
  have hθE : θ ∈ E' := by rw [← SetLike.mem_coe, hE']; exact hθh
  have hsub1 : ((K ⊔ k⟮θ⟯ : IntermediateField k Ω) : Set Ω) ⊆ henselization w K := by
    rw [← hE']; exact sup_le hKE (adjoin_simple_le_iff.2 hθE)
  have hτK' : ∀ j, τ j ∈ K' := fun j => subset_adjoin k _ (Or.inl ⟨j, rfl⟩)
  have hle : K' ≤ K ⊔ k⟮θ⟯ := adjoin_le_iff.2 (by
    rintro a (⟨j, rfl⟩ | ha)
    · exact (le_sup_left : K ≤ K ⊔ k⟮θ⟯) (τ₂ j).2.1
    · rw [Set.mem_singleton_iff] at ha; subst ha
      exact (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a))
  have hsub' : (K' : Set Ω) ⊆ henselization w K := fun a ha => hsub1 (hle ha)
  have hK'fin : Algebra.EssFiniteType k K' :=
    essFiniteType_iff.2 (fg_adjoin_of_finite ((Set.finite_range τ).union (Set.finite_singleton θ)))
  have hK₁fin : Algebra.EssFiniteType k (K ⊔ k⟮θ⟯ : IntermediateField k Ω) :=
    essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK.1) (fg_adjoin_of_finite (Set.finite_singleton θ)))
  obtain ⟨t0, ht0, ht1⟩ := hG.2.1
  have hvff : ∀ M : IntermediateField k Ω, Algebra.EssFiniteType k M → IsValuedFunctionFieldOverGround k (restrict w M) := fun M hM =>
    ⟨hM, hG, ⟨algebraMap k M t0, ht0, ht1⟩⟩
  have hxi : IsValueIndependent k w (fun i => τ (e.symm (Sum.inl i))) := valuationIndependent_of_map Gr T hxw Cf.valIndep
  have hWi : IsResidueAlgIndependent k w (fun l => τ (e.symm (Sum.inr (Sum.inr l)))) :=
    residueIndependent_of_map Gr T hpδ2 hδ21 (fun l => hN (Sum.inr (Sum.inr l))) Cf.resIndep
  have hx1 : ∀ i, w (τ (e.symm (Sum.inl i))) < 1 := fun i => by rw [hxw]; exact (Cf.x_mem i).2
  have hy1 : ∀ j, w (τ (e.symm (Sum.inr (Sum.inl j))) - 1) < 1 := fun j => by
    have h1 : groundFieldInvariant w wf sh (δ ^ 2) (τ (e.symm (Sum.inr (Sum.inl j))) - 1) (Cf.y j) := by
      have := (hN (Sum.inr (Sum.inl j))).sub T hpδ2 groundFieldInvariant.one
      simpa [tauConstant] using this
    exact (h1.lt_one_iff T hδ21).2 (Cf.y_mem j).2
  obtain ⟨hr', hs'⟩ := rank_eq_of_le_of_le hG hK.1 hK'fin hsub' (fun i => hτK' _) (fun l => hτK' _) hxi hWi
    (Cf.r_eq.trans hr) (Cf.s_eq.trans hs)
  have hTranscendenceBasis := (ShapeInvariance.exists_subfield hw hgood hsub' (τ' := fun j => ⟨τ j, hτK' j, (τ₂ j).2.2⟩) (fun _ => rfl)).1
  have htr : Algebra.trdeg k K' = n := by
    have := hTranscendenceBasis.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  have hcard : Cf.r + Cf.c + Cf.s = n := by
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at h1
    omega
  obtain ⟨C, -⟩ := exists_chart_normalForm hG K' Cf.r Cf.c Cf.s π x0 _ _ _ θ G (generates_field e τ θ) hπ0 hπ1 hprod hx01 hx1 hy1
    hxi hWi hGm (fun m => by rw [← generates_ring w e τ x0]; exact hGB m) hθ0 hdθ hr' hs' (by rw [htr, hcard])
  exact ⟨θ, K', π, x0, C, hsub1, hle, hvff _ hK'fin, hvff _ hK₁fin, hτK', rfl, hprod, hpi,
    G, θf, Gf, ⟨hGm, hGB, hθ0, hdθ⟩, hstd, hGdeg, hGN4, hθN4⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
