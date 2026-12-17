import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : LogChart n S} {CB : LogChart nB SB} {B : BaseChartLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]

theorem map_eq_zero_of_mem_span_range {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {ι : Type*} (g : ι → R)
    (h : ∀ i, f (g i) = 0) {z : R} (hz : z ∈ Ideal.span (Set.range g)) : f z = 0 := by
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker f :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hle hz

noncomputable def evalZeroQuotient (B : BaseChartLift p CB l C) (N : ℕ) :
    MvPolynomial (Fin nB) S ⧸
      Ideal.span (Set.range fun i => MvPolynomial.C (baseMonomialPow p B N) * (MvPolynomial.X i : MvPolynomial (Fin nB) S))
      →+* S :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (RingHom.id S) 0)
    (fun _ ha => map_eq_zero_of_mem_span_range _ _ (fun i => by simp) ha)

noncomputable def zeroSection (G : EtaleDeformationData p B N S₁) : S₁ →+* S ⧸ Ideal.span {C.equation p} :=
  (Ideal.Quotient.mk _).comp ((evalZeroQuotient B N).comp G.r)

theorem quotientInverse_eval₂Hom (G : EtaleDeformationData p B N S₁) (y : MvPolynomial (Fin nB) S) :
    G.r (MvPolynomial.eval₂Hom G.ι₁ G.bv y) = Ideal.Quotient.mk _ y := by
  have h := RingHom.congr_fun G.hr y
  rwa [RingHom.comp_apply] at h

theorem quotientInverse_structureMap (G : EtaleDeformationData p B N S₁) (s : S) : G.r (G.ι₁ s) = Ideal.Quotient.mk _ (MvPolynomial.C s) := by
  simpa using quotientInverse_eval₂Hom G (MvPolynomial.C s)

theorem quotientInverse_var (G : EtaleDeformationData p B N S₁) (i : Fin nB) : G.r (G.bv i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  simpa using quotientInverse_eval₂Hom G (MvPolynomial.X i)

theorem zeroSection_structureMap (G : EtaleDeformationData p B N S₁) (s : S) : zeroSection G (G.ι₁ s) = Ideal.Quotient.mk _ s := by
  simp [zeroSection, evalZeroQuotient, quotientInverse_structureMap]

theorem zeroSection_var (G : EtaleDeformationData p B N S₁) (i : Fin nB) : zeroSection G (G.bv i) = 0 := by
  simp [zeroSection, evalZeroQuotient, quotientInverse_var]

theorem zeroSection_deformedEquation (G : EtaleDeformationData p B N S₁) : zeroSection G G.FFn = 0 := by
  have h := map_eq_zero_of_mem_span_range (zeroSection G) _ (fun i => by rw [map_mul, zeroSection_var, mul_zero]) G.hFFmod
  rw [map_sub, zeroSection_structureMap, sub_eq_zero] at h
  rw [h, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

noncomputable def zeroSectionQuotient (G : EtaleDeformationData p B N S₁) : S₁ ⧸ Ideal.span {G.FFn} →+* S ⧸ Ideal.span {C.equation p} :=
  Ideal.Quotient.lift _ (zeroSection G) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, zeroSection_deformedEquation, mul_zero])

theorem zeroSectionQuotient_mk (G : EtaleDeformationData p B N S₁) (z : S₁) : zeroSectionQuotient G (Ideal.Quotient.mk _ z) = zeroSection G z := rfl

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction
