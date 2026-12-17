import Foliation.AllRanks.Local.Slicing.SliceLemmaParts
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem completionFlow_respects_ring_structure {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hcmp : IsCompletionMap P.chart cmp)
    {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
    (huth : IsCompletionImage P.chart cmp P.sliceElement uth) :
    (∀ f g, completionFlow Vh uth (f + g) = completionFlow Vh uth f + completionFlow Vh uth g) ∧
    (∀ f g, completionFlow Vh uth (f * g) = completionFlow Vh uth f * completionFlow Vh uth g) ∧ completionFlow Vh uth 1 = 1 ∧
    (∀ z : P.chart.R, completionFlow Vh uth (cmp z) = 0 ↔ ∃ w ∈ P.chart.R, (z : E) = P.sliceElement * w) ∧
    (∀ v : ChartVars P.chart, (v.isLeft ∨ ∃ i, v = .inr (.inl i)) →
      ∃ w : ChartCompletion P.chart, IsUnit w ∧ w - 1 ∈ Ideal.span {uth} ∧ completionFlow Vh uth (MvPowerSeries.X v) = w * MvPowerSeries.X v) := by
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  obtain ⟨-, h4⟩ := h5.2.2.2 cmp hcmp
  obtain ⟨⟨hadd, hmul, hone, -, -, -, -, -, hker, -⟩, -, hiii, -⟩ := h4 Vh hVh uth huth
  exact ⟨hadd, hmul, hone, hker, hiii⟩

section Th

variable {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {cmp : P.chart.R →+* ChartCompletion P.chart} (hcmp : IsCompletionMap P.chart cmp)
  {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart}
  (huth : IsCompletionImage P.chart cmp P.sliceElement uth) (epsh : ChartCompletion P.chart →+* Ω)

noncomputable def phiLRingHom : ChartCompletion P.chart →+* ChartCompletion P.chart :=
  phiLRingEnd P Vh uth (completionFlow_respects_ring_structure P hP hcmp hVh huth).1 (completionFlow_respects_ring_structure P hP hcmp hVh huth).2.1
    (completionFlow_respects_ring_structure P hP hcmp hVh huth).2.2.1

theorem phiLRingHom_apply (f : ChartCompletion P.chart) : phiLRingHom P hP hcmp hVh huth f = completionFlow Vh uth f := rfl

noncomputable def twistedEval : P.chart.R →+* Ω := epsh.comp ((phiLRingHom P hP hcmp hVh huth).comp cmp)

theorem twistedEval_apply (z : P.chart.R) : twistedEval P hP hcmp hVh huth epsh z = epsh (completionFlow Vh uth (cmp z)) := rfl

noncomputable abbrev toSliceRing : P.chart.R →+* P.sliceRing jH := jH.rangeRestrict.toRingHom

theorem toSliceRing_surjective : Function.Surjective (toSliceRing P jH) := AlgHom.rangeRestrict_surjective jH

theorem ker_toSliceRing_le_ker_twistedEval (hj : P.IsSliceMap jH) : RingHom.ker (toSliceRing P jH) ≤ RingHom.ker (twistedEval P hP hcmp hVh huth epsh) := by
  intro z hz
  have hz0 : jH z = 0 := congrArg Subtype.val (hz : toSliceRing P jH z = 0)
  obtain ⟨w, hw, hzw⟩ := (hj.2.1 z).mp hz0
  have : completionFlow Vh uth (cmp z) = 0 := ((completionFlow_respects_ring_structure P hP hcmp hVh huth).2.2.2.1 z).mpr ⟨w, hw, hzw⟩
  show epsh (completionFlow Vh uth (cmp z)) = 0
  rw [this, map_zero]

noncomputable def twistedPrime : Ideal (P.sliceRing jH) := Ideal.map (toSliceRing P jH) (RingHom.ker (twistedEval P hP hcmp hVh huth epsh))

theorem twistedPrime_isPrime (hj : P.IsSliceMap jH) : (twistedPrime P jH hP hcmp hVh huth epsh).IsPrime := by
  haveI : (RingHom.ker (twistedEval P hP hcmp hVh huth epsh)).IsPrime := RingHom.ker_isPrime _
  exact Ideal.map_isPrime_of_surjective (toSliceRing_surjective P jH) (ker_toSliceRing_le_ker_twistedEval P jH hP hcmp hVh huth epsh hj)

theorem mem_twistedPrime (w : P.sliceRing jH) :
    w ∈ twistedPrime P jH hP hcmp hVh huth epsh ↔ ∃ z : P.chart.R, jH z = w ∧ epsh (completionFlow Vh uth (cmp z)) = 0 := by
  rw [twistedPrime, Ideal.mem_map_iff_of_surjective _ (toSliceRing_surjective P jH)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, rfl, hz⟩
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz0, Subtype.ext hz⟩

theorem sliceScaledNormalization_le_RH : P.sliceScaledNormalization jH ≤ P.sliceRing jH := by
  rintro _ ⟨z, -, rfl⟩
  exact jH.mem_range_self z

noncomputable def twistedPrimeSharp : Ideal (P.sliceScaledNormalization jH) :=
  (twistedPrime P jH hP hcmp hVh huth epsh).comap (Subalgebra.inclusion (sliceScaledNormalization_le_RH P jH)).toRingHom

theorem twistedPrimeSharp_isPrime (hj : P.IsSliceMap jH) : (twistedPrimeSharp P jH hP hcmp hVh huth epsh).IsPrime := by
  haveI := twistedPrime_isPrime P jH hP hcmp hVh huth epsh hj
  exact Ideal.comap_isPrime _ _

theorem mem_twistedPrimeSharp (w : P.sliceScaledNormalization jH) :
    w ∈ twistedPrimeSharp P jH hP hcmp hVh huth epsh ↔ ∃ z : P.chart.R, jH z = w ∧ epsh (completionFlow Vh uth (cmp z)) = 0 := by
  rw [twistedPrimeSharp, Ideal.mem_comap]
  exact mem_twistedPrime P jH hP hcmp hVh huth epsh _

theorem twistedEval_boundary_ne_zero (hP' : P.IsAdmissible n ρ) (heps : P.IsContinuousPointExtension cmp epsh) (i : Fin P.chart.r) (h : scaledBoundary P.chart P.boundaryScale (.inl i) ∈ P.chart.R) :
    twistedEval P hP hcmp hVh huth epsh ⟨_, h⟩ ≠ 0 := by
  obtain ⟨hS, -, hR1, hR1R, -, -⟩ := hP'
  have hepR : P.boundaryScale (.inl i) ∈ P.chart.R := hR1R.1 _

  have hepU : IsUnit (⟨P.boundaryScale (.inl i), hepR⟩ : P.chart.R) := by
    obtain ⟨hpR, -, hinvR⟩ := hR1.2.2.2.1 (.inl i)
    have hO1R : ∀ z ∈ chartIntersectBase P.chart, z ∈ P.chart.R := fun z hz => hz.1
    have hmp : 0 < P.chart.chartRootOrder := hS.isOfRationalType.2.1.2.1
    have hne : P.boundaryScale (.inl i) ^ P.chart.chartRootOrder ≠ 0 := (hR1.2.2.2.1 (.inl i)).2.1
    have hu : IsUnit ((⟨P.boundaryScale (.inl i), hepR⟩ : P.chart.R) ^ P.chart.chartRootOrder) := by
      refine ⟨⟨_, ⟨(P.boundaryScale (.inl i) ^ P.chart.chartRootOrder)⁻¹, hO1R _ hinvR⟩, ?_, ?_⟩, rfl⟩ <;>
        (apply Subtype.ext; simp [hne])
    exact (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp hmp)).mp hu
  have hsplit : (⟨scaledBoundary P.chart P.boundaryScale (.inl i), h⟩ : P.chart.R) = ⟨P.boundaryScale (.inl i), hepR⟩ * P.chart.monomialParam i := rfl
  rw [hsplit, map_mul]
  refine mul_ne_zero ((hepU.map (twistedEval P hP hcmp hVh huth epsh)).ne_zero) ?_
  rw [twistedEval_apply]
  have hX : cmp (P.chart.monomialParam i) = MvPowerSeries.X (.inl i) := hcmp.2 (.inl i)
  obtain ⟨w, hw, -, hΦ⟩ := (completionFlow_respects_ring_structure P hP hcmp hVh huth).2.2.2.2 (.inl i) (Or.inl rfl)
  rw [hX, hΦ, map_mul, ← hX, heps.1]
  exact mul_ne_zero (hw.map epsh).ne_zero (hS.isOfRationalType.2.1.2.2.2.1 i)

end Th

end Foliation.AllRanks.Local.Slicing
