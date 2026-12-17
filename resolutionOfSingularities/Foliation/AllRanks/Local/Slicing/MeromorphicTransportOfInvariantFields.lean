import Foliation.AllRanks.Local.Slicing.MeromorphicContinuousFields

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_restrictedDerivation (zbs : Fin P.chart.r ⊕ Fin D.numBoundary → P.sliceScaledNormalization Q.sliceMap)
    (h4 : ∀ θ ∈ P.sliceTangentDerivations, ∃ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) (P.sliceScaledNormalization Q.sliceMap) zbs, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale,
      ∀ h : z ∈ P.chart.R, ((δ ⟨Q.sliceMap ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization Q.sliceMap) : Q.sliceAmbient) = P.sliceMapExtendByZero Q.sliceMap (θ z))
    (θ : Derivation k E E) (hθ : θ ∈ P.sliceTangentDerivations) : ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, P.RestrictsToSlice Q.sliceMap θ δ := by
  obtain ⟨δ0, hδ0, he⟩ := h4 θ hθ
  obtain ⟨θ', -, hθ'⟩ := (Submodule.mem_inf.mp hδ0).2
  refine ⟨θ', fun z hz hR _ => ?_⟩
  have e1 : P.sliceMapExtendByZero Q.sliceMap z = ((⟨Q.sliceMap ⟨z, hR⟩, ⟨⟨z, hR⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization Q.sliceMap) : Q.sliceAmbient) := sliceMapExtendByZero_apply_of_mem_R P Q.sliceMap hR
  rw [e1, hθ', he z hz hR]

theorem lie_smul_eq_zero_of_apply_eq_zero (V Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (a : ChartCompletion P.chart) (ha : V a = 0)
    (hY : ⁅V, Y⁆ = 0) : ⁅V, a • Y⁆ = 0 := by
  refine Derivation.ext (fun x => ?_)
  have h1 := congrArg (fun d : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart) => d x) hY
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h1 ⊢
  rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, Derivation.leibniz, ha, smul_zero,
    add_zero, smul_eq_mul, ← mul_sub, h1, MulZeroClass.mul_zero]

set_option maxHeartbeats 2000000 in

theorem isTransportedAlongCompletion_of_invariantField {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ)
    (h3a : ∀ θ ∈ P.sliceTangentDerivations, ∃! Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation ∧
      ∀ (z : P.chart.R) (h : θ z ∈ P.chart.R), Y (Q.completionFlowMap (Q.completionMap z)) = Q.completionFlowMap (Q.completionMap ⟨θ z, h⟩))
    (h3b : ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, ∃ (m : ℕ) (a : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E),
      (∀ i, Q.completedDerivation (a i) = 0 ∧ θs i ∈ P.sliceTangentDerivations) ∧
      ∀ (z : P.chart.R) (h : ∀ i, θs i z ∈ P.chart.R), Y (Q.completionFlowMap (Q.completionMap z)) = ∑ i, a i * Q.completionFlowMap (Q.completionMap ⟨θs i z, h i⟩))
    (h3c : ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, (∀ z : P.chart.R, Y (Q.completionFlowMap (Q.completionMap z)) = 0) → Y = 0)
    (hδex : ∀ θ ∈ P.sliceTangentDerivations, ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, P.RestrictsToSlice Q.sliceMap θ δ) :
    ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, IsTransportedAlongCompletion Q Y := by
  have hP : P.IsAdmissible n ρ := hQ.1
  intro Y hY
  obtain ⟨m, a, θs, hs, hYe⟩ := h3b Y hY
  choose Yi hYi _ using fun i => h3a (θs i) (hs i).2
  choose δ hδ using fun i => hδex (θs i) (hs i).2
  have hR : ∀ i (z : P.chart.R), θs i z ∈ P.chart.R := fun i z => (foliationLogDerivations_subset_chartFoliationLogDerivations P hP (hs i).2.1).2.1 z z.2
  have hgood : ∀ i, IsTransportedAlongCompletion Q (Yi i) := by
    intro i
    obtain ⟨Ybu, hYbu⟩ := restrictedFieldTransportExists k Ω n ρ E D P Q hQ (θs i) (hs i).2 (δ i) (hδ i)
    exact ⟨Ybu, hYbu.1, restrictedFieldTransport_apply_transport Q hQ (θs i) (hs i).2 (Yi i) (hYi i).1 (hYi i).2 (δ i) (hδ i) Ybu hYbu⟩
  have hsum : IsTransportedAlongCompletion Q (∑ i, a i • Yi i) := isTransportedAlongCompletion_sum Q _ _ (fun i _ => (hgood i).smul Q (a i))

  have hTTVsub : Y - ∑ i, a i • Yi i ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation := by
    refine ⟨Submodule.sub_mem _ hY.1 (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hYi i).1.1)), ?_⟩
    rw [lie_sub, lie_sum, hY.2, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero (fun i _ => lie_smul_eq_zero_of_apply_eq_zero (P := P) Q.completedDerivation (Yi i) (a i) (hs i).1 (hYi i).1.2)
  have hkill : ∀ z : P.chart.R, (Y - ∑ i, a i • Yi i) (Q.completionFlowMap (Q.completionMap z)) = 0 := by
    intro z
    rw [Derivation.sub_apply, derivation_sum_apply, hYe z (fun i => hR i z), sub_eq_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Derivation.smul_apply, smul_eq_mul, (hYi i).2 z (hR i z)]
  have e : Y = ∑ i, a i • Yi i := sub_eq_zero.mp (h3c _ hTTVsub hkill)
  rw [e]; exact hsum

end Foliation.AllRanks.Local.Slicing
