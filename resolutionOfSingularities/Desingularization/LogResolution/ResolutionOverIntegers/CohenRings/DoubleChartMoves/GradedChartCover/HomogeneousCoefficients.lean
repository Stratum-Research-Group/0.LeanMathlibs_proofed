import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.AwayReducedModMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.CoeffComponent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity DirectSum

universe w w'

variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]
  {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C} {N : ℕ} {S₁ : Type w} [CommRing S₁]
  {ι : Type*} [AddCommGroup ι] [DecidableEq ι]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.decompose_eval₂Hom_eq_eval₂Hom_coeffComponent {R R₁ : Type w} [CommRing R] [CommRing R₁] (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜]
    (𝒜₁ : ι → AddSubgroup R₁) [GradedRing 𝒜₁] (j : R →+* R₁) (bv : Fin nB → R₁) (hι : ∀ w s, s ∈ 𝒜 w → j s ∈ 𝒜₁ w)
    (hb : ∀ i, bv i ∈ 𝒜₁ 0) (i : ι) (y : MvPolynomial (Fin nB) R) :
    (decompose 𝒜₁ (MvPolynomial.eval₂Hom j bv y) i : R₁) = MvPolynomial.eval₂Hom j bv (coeffComponent 𝒜 i y) := by
  induction y using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [coeffComponent_monomial, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial]
    have hm : (d.prod fun j e => bv j ^ e) ∈ 𝒜₁ 0 := by
      have := SetLike.prod_mem_graded 𝒜₁ (fun j => d j • (0 : ι)) (fun j => bv j ^ d j) (F := d.support)
        (fun j _ => SetLike.pow_mem_graded _ (hb j))
      simpa [Finsupp.prod] using this
    have h := coe_decompose_mul_add_of_right_mem 𝒜₁ (i := i) (a := j c) hm
    rw [add_zero] at h
    rw [h, decompose_map_of_mem_grading 𝒜 𝒜₁ j hι]
  | add a b ha hb =>
    simp only [map_add, decompose_add, DirectSum.add_apply, AddMemClass.coe_add, ha, hb, coeffComponent_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.coeff_mem_zero_of_eval₂Hom_mem_zero {R R₁ : Type w} [CommRing R] [CommRing R₁] (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜]
    (𝒜₁ : ι → AddSubgroup R₁) [GradedRing 𝒜₁] (j : R →+* R₁) (bv : Fin nB → R₁) (hι : ∀ w s, s ∈ 𝒜 w → j s ∈ 𝒜₁ w)
    (hb : ∀ i, bv i ∈ 𝒜₁ 0) (hinj : Function.Injective (MvPolynomial.eval₂Hom j bv)) (y : MvPolynomial (Fin nB) R)
    (hy : MvPolynomial.eval₂Hom j bv y ∈ 𝒜₁ 0) (d : Fin nB →₀ ℕ) : y.coeff d ∈ 𝒜 0 := by
  have h := decompose_eval₂Hom_eq_eval₂Hom_coeffComponent 𝒜 𝒜₁ j bv hι hb 0 y
  rw [decompose_of_mem_same 𝒜₁ hy] at h
  rw [hinj h, coeff_coeffComponent]
  exact SetLike.coe_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.exists_toReducedPoly_coeff_eq_mk_of_mem_zero (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C l) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁)
    (𝒢₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedModPowers S₁ (Ideal.span {(p : S₁), G.ι₁ C.monomial}) l) (hN : 1 ≤ N)
    (hι : ∀ w s, s ∈ 𝒢.𝒜 w → G.ι₁ s ∈ 𝒢₁.𝒜 w) (hb : ∀ i, G.bv i ∈ 𝒢₁.𝒜 0) {z : S₁} (hz : z ∈ 𝒢₁.𝒜 0)
    (d : Fin nB →₀ ℕ) : ∃ s ∈ 𝒢.𝒜 0, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.toReducedPoly G hN z).coeff d = Ideal.Quotient.mk _ s := by
  obtain ⟨y, hy⟩ := G.c3 1 z
  have hmap : C.completionIdeal.map G.ι₁ = Ideal.span {(p : S₁), G.ι₁ C.monomial} := by
    rw [StrictLogChart.completionIdeal, Ideal.map_span, Set.image_pair, map_natCast]
  let q := Ideal.Quotient.mk (Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ 1)
  let j : S ⧸ C.completionIdeal ^ 1 →+* S₁ ⧸ Ideal.span {(p : S₁), G.ι₁ C.monomial} ^ 1 :=
    Ideal.quotientMap _ G.ι₁ (by rw [← hmap, ← Ideal.map_pow]; exact Ideal.le_comap_map)
  have hE : ∀ y, MvPolynomial.eval₂Hom j (fun i => q (G.bv i)) (MvPolynomial.map (Ideal.Quotient.mk _) y) =
      q (MvPolynomial.eval₂Hom G.ι₁ G.bv y) := fun y =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (MvPolynomial.eval₂Hom j (fun i => q (G.bv i))).comp (MvPolynomial.map (Ideal.Quotient.mk _)))
      (g := q.comp (MvPolynomial.eval₂Hom G.ι₁ G.bv)) (fun s => by simp [j, q]) (fun i => by simp)) y
  have hinj : Function.Injective (MvPolynomial.eval₂Hom j (fun i => q (G.bv i))) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y', rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective x
    rw [hE, Ideal.Quotient.eq_zero_iff_mem] at hx
    have h1 := G.c3inj 1 y' hx
    rw [pow_one] at h1
    have hle : Ideal.span {(p : MvPolynomial (Fin nB) S), MvPolynomial.C C.monomial} ≤
        RingHom.ker (MvPolynomial.map (σ := Fin nB) (Ideal.Quotient.mk (C.completionIdeal ^ 1))) := by
      refine Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, ← map_natCast (MvPolynomial.C : S →+* MvPolynomial (Fin nB) S),
          MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.2 (by rw [pow_one]; exact Ideal.subset_span (by simp)),
          map_zero]
      · rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.map_C,
          Ideal.Quotient.eq_zero_iff_mem.2 (by rw [pow_one]; exact Ideal.subset_span (by simp)), map_zero]
    exact hle h1
  have key := @coeff_mem_zero_of_eval₂Hom_mem_zero nB (Fin l → ℤ) _ _ _ _ _ _ _ (𝒢.graded 1) _ (𝒢₁.graded 1) j (fun i => q (G.bv i))
    (by rintro w _ ⟨s, hs, rfl⟩; exact ⟨G.ι₁ s, hι w s hs, rfl⟩) (fun i => ⟨_, hb i, rfl⟩) hinj
    (MvPolynomial.map (Ideal.Quotient.mk _) y) (by rw [hE]; exact ⟨z, hz, Ideal.Quotient.eq.2 hy⟩) d
  obtain ⟨s, hs, e⟩ := key
  refine ⟨s, hs, ?_⟩
  rw [MvPolynomial.coeff_map] at e
  have e' : s - y.coeff d ∈ C.completionIdeal ^ 1 := Ideal.Quotient.eq.1 e
  rw [pow_one] at e'
  rw [toReducedPoly_eq_reducePoly_of_sub_mem G hN hy, MvPolynomial.coeff_map]
  exact (Ideal.Quotient.eq.2 e').symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection
