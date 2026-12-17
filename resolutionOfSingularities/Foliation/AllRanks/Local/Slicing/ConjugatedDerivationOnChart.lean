import Foliation.AllRanks.Local.Slicing.ConjugatedDerivationDenominators

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Main

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem conjDerivation_mem_chart_of_sliceLocalRing {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations)
    (δ : Derivation k Q.sliceAmbient Q.sliceAmbient) (hδ : P.RestrictsToSlice Q.sliceMap θs δ) :
    ∀ w ∈ P.sliceBaseRing Q.sliceMap, w ∈ Q.sliceChart.R ∧ conjDerivation Q.galoisTwist δ w ∈ Q.sliceChart.R := by
  have hP : P.IsAdmissible n ρ := hQ.1
  have h17 : ∀ w ∈ P.sliceScaledNormalization Q.sliceMap, Q.galoisTwist w ∈ Q.sliceChart.R ∧ Q.sliceChart.epsExtended (Q.galoisTwist w) = Q.slicePointValue w :=
    hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro w hw
  have hwK : w ∈ P.sliceField Q.sliceMap := IntermediateField.subset_adjoin k _ hw
  have hgw : Q.galoisTwist w = w := Q.galoisTwist.commutes ⟨w, hwK⟩
  have hgsw : Q.galoisTwist.symm w = w := Q.galoisTwist.symm.commutes ⟨w, hwK⟩
  refine ⟨hgw ▸ (h17 w (sliceLocalRing_le_sliceStrictLocalRing P Q.sliceMap hw)).1, ?_⟩
  obtain ⟨z', hz', hzw⟩ := Subalgebra.mem_map.mp hw
  have hz'O : (z' : E) ∈ chartIntersectBase P.chart := hz'
  have hOsh : (z' : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := mem_scaledBoundaryNormalization_of_mem_o1 P hz'O
  have hθOsh : θs z' ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hθs.1.2.1 _ hOsh
  have hθR : θs z' ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP hθOsh
  rw [conjDerivation_apply, hgsw, ← hzw, ← sliceMapExtendByZero_coe P Q.sliceMap z', hδ _ hOsh z'.2 hθR, sliceMapExtendByZero_apply_of_mem_R P Q.sliceMap hθR]
  exact (h17 _ (Subalgebra.mem_map.mpr ⟨⟨θs z', hθR⟩, hθOsh, rfl⟩)).1

theorem conjDerivation_mem_chartFractionField {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations)
    (δ : Derivation k Q.sliceAmbient Q.sliceAmbient) (hδ : P.RestrictsToSlice Q.sliceMap θs δ) :
    ∀ z ∈ IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient),
      conjDerivation Q.galoisTwist δ z ∈ IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient) := by
  have hSl : P.IsSliceMap Q.sliceMap := hQ.2.2.1
  have hO := conjDerivation_mem_chart_of_sliceLocalRing Q hQ θs hθs δ hδ
  set L := IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient)
  intro z hz
  refine derivation_mem_of_isAlgebraic_subfield (conjDerivation Q.galoisTwist δ) L L.toSubalgebra (fun x hx => hx) (P.sliceField Q.sliceMap) ?_ z hz
    (hSl.2.2.isAlgebraic z)
  unfold SliceChoices.sliceField
  rw [IntermediateField.adjoin_le_iff]
  intro w hw
  exact ⟨IntermediateField.subset_adjoin k _ (hO w hw).1, IntermediateField.subset_adjoin k _ (hO w hw).2⟩

set_option maxHeartbeats 1000000 in

theorem exists_den_conjDerivation_chart {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations)
    (δ : Derivation k Q.sliceAmbient Q.sliceAmbient) (hδ : P.RestrictsToSlice Q.sliceMap θs δ) :
    ∃ h ∈ Q.sliceChart.R, h ≠ 0 ∧ ∀ z ∈ Q.sliceChart.R, h * conjDerivation Q.galoisTwist δ z ∈ Q.sliceChart.R := by
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hH : IsHenselizationAtOrigin Q.sliceChart.κ Q.sliceChart.R Q.sliceChart.vars := hRat.1.isHenselizationAtOrigin
  have hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R := hH.1
  have hF := conjDerivation_mem_chartFractionField Q hQ θs hθs δ hδ
  set Dg := conjDerivation Q.galoisTwist δ
  have hRL : ∀ x ∈ Q.sliceChart.R, x ∈ IntermediateField.adjoin k (Q.sliceChart.R : Set Q.sliceAmbient) :=
    fun x hx => IntermediateField.subset_adjoin k _ hx
  obtain ⟨h, hR, h0, hh⟩ := exists_common_denominator Q.sliceChart.R
    (Sum.elim (fun v : ChartVars Q.sliceChart => Dg (Q.sliceChart.vars v)) (fun j : Fin Q.sliceChart.d => Dg (Q.sliceChart.transcendenceBasis j)))
    (fun i => by
      cases i with
      | inl v => exact exists_den_of_mem_adjoin Q.sliceChart.R (hF _ (hRL _ (Q.sliceChart.vars v).2))
      | inr j => exact exists_den_of_mem_adjoin Q.sliceChart.R (hF _ (hRL _ (hk _ (hRat.1.transcendenceBasis_mem j)))))
  set Δ : Derivation k Q.sliceAmbient Q.sliceAmbient := h • Dg
  have hΔ : ∀ w, Δ w = h * Dg w := fun w => rfl
  have hκ : ∀ c ∈ Q.sliceChart.κ, Δ c ∈ Q.sliceChart.R := by
    obtain ⟨hle, hfin⟩ := hRat.1.κ_fin
    intro c hc
    refine derivation_mem_of_isAlgebraic_subfield Δ Q.sliceChart.κ Q.sliceChart.R hk (IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis)) ?_ c hc ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨hRat.1.transcendenceBasis_mem j, by rw [hΔ]; exact hh (.inr j)⟩
    · have hc' : c ∈ IntermediateField.extendScalars hle := hc
      have hi : IsIntegral (IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis))
          (⟨c, hc'⟩ : IntermediateField.extendScalars hle) := IsIntegral.of_finite _ _
      exact (hi.map (IsScalarTower.toAlgHom (IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis))
        (IntermediateField.extendScalars hle) Q.sliceAmbient)).isAlgebraic
  refine ⟨h, hR, h0, fun z hz => ?_⟩
  rw [← hΔ]
  exact derivation_mem_of_isHenselizationAtOrigin Q.sliceChart.κ Q.sliceChart.R Q.sliceChart.vars hH Δ hκ (fun v => hh (.inl v)) z hz

end Main

end Foliation.AllRanks.Local.Slicing
