import Foliation.AllRanks.Local.Slicing.ChartLocalToCompletion
import Foliation.AllRanks.Local.Slicing.DerivationsEssEtaleExtension

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

section Den

variable (C : RationalChart D)

theorem chart_le_Rtt : C.R ≤ chartLocalizationAtCentre C := le_localizationAt C.R C.epsKernel (isPrime_ttI C)

theorem mem_Rtt_iff_div (z : E) : z ∈ chartLocalizationAtCentre C ↔ ∃ a b : C.R, b ∉ C.epsKernel ∧ z = (a : E) / (b : E) :=
  mem_localizationAt_iff C.R C.epsKernel (isPrime_ttI C) z

theorem exists_common_denominator_Rtt {ι : Type*} [Fintype ι] (v : ι → E) (hv : ∀ i, v i ∈ chartLocalizationAtCentre C) :
    ∃ s : C.R, s ∉ C.epsKernel ∧ ∀ i, (s : E) * v i ∈ C.R := by
  classical
  choose a b hb he using fun i => (mem_Rtt_iff_div C (v i)).1 (hv i)
  refine ⟨∏ i, b i, ?_, fun i => ?_⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hb i hi
  · have hb0 : ((b i : C.R) : E) ≠ 0 := coe_ne_zero_of_not_mem_prime C.R C.epsKernel (isPrime_ttI C) (hb i)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), he i, Subalgebra.coe_mul, mul_assoc,
      mul_div_cancel₀ _ hb0]
    exact C.R.mul_mem (∏ j ∈ Finset.univ.erase i, b j).2 (a i).2

end Den

section PreR

variable (P : SliceChoices D) {n ρ : ℕ} (hP : P.IsAdmissible n ρ)

include hP in

theorem exists_denominator_derivation_Rtt {θ : Derivation k E E} (hθ : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart) :
    ∃ s : P.chart.R, s ∉ P.chart.epsKernel ∧ ∀ z ∈ P.chart.R, (s : E) * θ z ∈ P.chart.R := by
  classical
  haveI := scaledBoundaryNormalization_essFiniteType P hP
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k (scaledBoundaryNormalization P.chart P.boundaryScale)).mp inferInstance
  have hOR : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, z ∈ P.chart.R := fun z hz => scaledBoundaryNormalization_le_R P hP hz
  obtain ⟨s, hs, hsv⟩ := exists_common_denominator_Rtt P.chart (fun l : σ => θ ((l : scaledBoundaryNormalization P.chart P.boundaryScale) : E))
    (fun l => hθ _ (chart_le_Rtt P.chart (hOR _ (l : scaledBoundaryNormalization P.chart P.boundaryScale).2)))
  refine ⟨s, hs, ?_⟩
  have hOs : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ((s : E) • θ) z ∈ P.chart.R :=
    derivation_apply_mem_of_localization_generators (A := scaledBoundaryNormalization P.chart P.boundaryScale) (B := P.chart.R) (fun z hz => hOR z hz) (σ : Set (scaledBoundaryNormalization P.chart P.boundaryScale)) (by
      intro z; obtain ⟨t, ht, hu, hzt⟩ := hσ z; exact ⟨t, ht, hu, hzt⟩) ((s : E) • θ) (by
      intro l hl
      rw [Derivation.smul_apply, smul_eq_mul]
      exact hsv ⟨l, hl⟩)
  intro z hz
  have := derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into hP.2.2.2.1.2.2.1 hOs z hz
  rwa [Derivation.smul_apply, smul_eq_mul] at this

include hP in

theorem inv_xp_mem_Rtt (j : Fin P.chart.r) : ((P.chart.monomialParam j : P.chart.R) : E)⁻¹ ∈ chartLocalizationAtCentre P.chart := by
  have hne : P.chart.monomialParam j ∉ P.chart.epsKernel := fun h => hP.1.isOfRationalType.2.1.2.2.2.1 j h
  exact (mem_Rtt_iff_div P.chart _).2 ⟨1, P.chart.monomialParam j, hne, by rw [OneMemClass.coe_one, one_div]⟩

include hP in

theorem exists_denominator_isLogDerivation_Rtt {θ : Derivation k E E} (hθ : ∀ z ∈ chartLocalizationAtCentre P.chart, θ z ∈ chartLocalizationAtCentre P.chart)
    (hσ : ∀ i, ∃ w ∈ chartLocalizationAtCentre P.chart, θ (P.chart.sigmaE i) = P.chart.sigmaE i * w) :
    ∃ s : P.chart.R, s ∉ P.chart.epsKernel ∧ IsLogDerivation P.chart.R (chartBoundary P.chart) ((s : E) • θ) := by
  classical
  obtain ⟨s0, hs0, hs0R⟩ := exists_denominator_derivation_Rtt P hP hθ

  have hw : ∀ b : Fin P.chart.r ⊕ Fin D.numBoundary, ∃ w ∈ chartLocalizationAtCentre P.chart, θ (chartBoundary P.chart b) = chartBoundary P.chart b * w := by
    rintro (j | i)
    · refine ⟨θ (P.chart.xPrimeE j) * (P.chart.xPrimeE j)⁻¹, (chartLocalizationAtCentre P.chart).mul_mem (hθ _ (chart_le_Rtt P.chart (P.chart.monomialParam j).2))
        (inv_xp_mem_Rtt P hP j), ?_⟩
      have hne : P.chart.xPrimeE j ≠ 0 := fun h0 => hP.1.isOfRationalType.2.1.2.2.2.1 j (by
        have : P.chart.monomialParam j = 0 := Subtype.ext h0
        rw [this, map_zero])
      show θ (P.chart.xPrimeE j) = P.chart.xPrimeE j * (θ (P.chart.xPrimeE j) * (P.chart.xPrimeE j)⁻¹)
      field_simp
    · exact hσ i
  choose w hwR hwe using hw
  obtain ⟨s1, hs1, hs1w⟩ := exists_common_denominator_Rtt P.chart w hwR
  refine ⟨s0 * s1, fun h => ((isPrime_ttI P.chart).mem_or_mem h).elim hs0 hs1, fun z hz => ?_, fun b => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, mul_comm (s0 : E), mul_assoc]
    exact P.chart.R.mul_mem s1.2 (hs0R z hz)
  · refine ⟨(s0 : E) * ((s1 : E) * w b), P.chart.R.mul_mem s0.2 (hs1w b), ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul, hwe b, Subalgebra.coe_mul]
    ring

end PreR

end Foliation.AllRanks.Local.Slicing
