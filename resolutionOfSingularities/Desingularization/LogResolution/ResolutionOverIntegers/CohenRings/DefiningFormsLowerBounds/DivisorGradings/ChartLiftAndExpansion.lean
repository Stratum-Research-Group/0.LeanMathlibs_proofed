import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ChartLiftAndExpansionFormulation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltPointChartLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem existsChartLiftAndExpansion (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e' m : ℕ} (s : Fin e' → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ExistsChartLiftAndExpansion Λ p κ red s t φ := by
  intro _ K _ _ O _ _ _ V π U c P x hU hxA huc hx1 hIsU
  have hAC := hU.1
  have hCy := hU.2.2.1
  let ι := AlgHom.id Λ K
  have hAR : ∀ a ∈ c.A, a ∈ x := by
    obtain ⟨q, -, e⟩ := hxA
    intro a ha; rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1 := fun a ha => ⟨huc.1 (hAR a ha), (huc.2 a (hAR a ha)).1⟩
  obtain ⟨hN1, hdom, -, -, hN0, hN6, hN7⟩ := hCy P.ξ P.dist
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  let ψ : c.A →+* P.R :=
    RingHom.codRestrict ((ι : K →+* K).comp c.A.val.toRingHom) P.R (fun a => (hA a a.2).1)
  let g : c.A →+* UntiltField V P.ξ := (P.η : P.R →+* UntiltField V P.ξ).comp ψ
  have hv : ∀ a : c.A, (untiltFieldNorm V P.ξ (g a) : ℝ) = P.seminorm (ι ((a : c.A) : K)) := by
    intro a
    unfold UntiltPoint.seminorm
    rw [dif_pos (hA _ a.2).1]
    rfl
  obtain ⟨g₀, hg₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.exists_factor_untiltRing_of_untiltFieldNorm_le_one P.dist g fun a => by
    have h1 : (untiltFieldNorm V P.ξ (g a) : ℝ) ≤ 1 := by rw [hv]; exact (hA _ a.2).2
    exact_mod_cast h1
  set mA : c.A := ∏ i, c.xA i ^ c.C.α i
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i
  have hgm0 : g mA ≠ 0 := fun h0 => (P.ker ⟨_, (hA _ mA.2).1⟩).1 h0 hIsU
  have hlt₀ : untiltRingNorm V P.ξ (g₀ mA) < 1 := by
    have h2 : P.seminorm ((mA : c.A) : K) < 1 := by
      refine (huc.2 _ (hAR _ mA.2)).2.2 (fun hu => hx1 ?_)
      rw [c.pi x hxA]
      refine (Submodule.mem_span_singleton (R := x)).2 ⟨⟨_, hu.2.2⟩, ?_⟩
      exact inv_mul_cancel₀ hu.2.1
    rw [← hN6, hg₀]
    have : (untiltFieldNorm V P.ξ (g mA) : ℝ) < 1 := by rw [hv]; exact h2
    exact_mod_cast this
  obtain ⟨η, hηg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension p π U c O V hAC hCy P.ξ P.dist g₀ hlt₀
  have hFF : η (c.C.definingEquation p) = 0 := by
    rw [hηg 0 (c.C.definingEquation p) (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl), map_zero]
  have hmm : η mm = g₀ mA := hηg mA mm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  have hti : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    apply hgm0
    have hti' : η (c.C.coord i) = g₀ (c.xA i) := hηg (c.xA i) (c.C.coord i) (c.hx i).symm
    have hg0 : g (c.xA i) = 0 := by rw [← hg₀, ← hti', h0, map_zero]
    simp only [mA, map_prod, map_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hg0]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hlt' : untiltRingNorm V P.ξ (η mm) < 1 := by rw [hmm]; exact hlt₀
  obtain ⟨j, τ, hlift, hmk, hsp⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  obtain ⟨J, hJ⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S c.C j).1
  refine ⟨j, τ, J, ⟨hA, hlift, fun a s' hs => ⟨(hA _ a.2).1, ?_⟩⟩, hJ, hsp⟩
  rw [hmk s', hηg a s' hs, hg₀]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
