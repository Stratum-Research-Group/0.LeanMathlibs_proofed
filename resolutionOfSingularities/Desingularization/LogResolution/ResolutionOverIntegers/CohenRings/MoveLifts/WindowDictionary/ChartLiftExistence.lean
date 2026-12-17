import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOfIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

namespace ChartLiftSupremum

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_isChartLift_of_pos_of_lt_one (hX : ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots Vp) (hCy : UntiltFieldIsValued Vp) {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : ZariskiChart p π U) (P : UntiltPoint Vp Λ K t) (R₀ : Subalgebra Λ K) (hc : IsCenter P R₀) (hc₀ : R₀ ∈ spec c.A)
    (hpos : 0 < P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : K))
    (hlt : P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) < 1) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (AlgHom.id Λ K) P j τ := by
  set ι := AlgHom.id Λ K
  have hAR : ∀ a ∈ c.A, a ∈ R₀ := fun a ha => ChartLiftSupremum.CoherentIdealMembership.le_of_mem_spec hc₀ ha
  have hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1 := fun a ha =>
    ⟨hc.1 (hAR a ha), (hc.2 a (hAR a ha)).1⟩
  obtain ⟨hN1, hdom, -, -, hN0, hN6, hN7⟩ := hCy P.ξ P.dist
  have hinj : Function.Injective (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) := IsFractionRing.injective _ _
  let ψ : c.A →+* P.R :=
    RingHom.codRestrict ((ι : K →+* K).comp c.A.val.toRingHom) P.R (fun a => (hA a a.2).1)
  let g : c.A →+* UntiltField Vp P.ξ := (P.η : P.R →+* UntiltField Vp P.ξ).comp ψ
  have hv : ∀ a : c.A, (untiltFieldNorm Vp P.ξ (g a) : ℝ) = P.seminorm (ι ((a : c.A) : K)) := by
    intro a
    unfold UntiltPoint.seminorm
    rw [dif_pos (hA _ a.2).1]
    rfl
  have hrange : ∀ a, g a ∈ (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)).range := by
    intro a
    have h1 : (untiltFieldNorm Vp P.ξ (g a) : ℝ) ≤ 1 := by rw [hv]; exact (hA _ a.2).2
    obtain ⟨x, hx⟩ := (hN7 (g a)).1 (by exact_mod_cast h1)
    exact ⟨x, hx⟩
  let e := RingEquiv.ofBijective (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let g₀ : c.A →+* UntiltRing Vp P.ξ := e.symm.toRingHom.comp (g.codRestrict _ hrange)
  have hg₀ : ∀ a, algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (g₀ a) = g a := by
    intro a
    have h2 := congrArg Subtype.val (e.apply_symm_apply ⟨g a, hrange a⟩)
    change ((e (g₀ a) : (algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)).range) : UntiltField Vp P.ξ) = g a
    exact h2
  set mA : c.A := ∏ i, c.xA i ^ c.C.α i
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i
  have hgm : (untiltFieldNorm Vp P.ξ (g mA) : ℝ) = P.seminorm ((mA : c.A) : K) := by rw [hv]; rfl
  have hgm0 : g mA ≠ 0 := by
    intro h0
    rw [h0, (hN0 0).2 rfl] at hgm
    push_cast at hgm
    linarith
  have hlt₀ : untiltRingNorm Vp P.ξ (g₀ mA) < 1 := by
    rw [← hN6, hg₀]
    have : (untiltFieldNorm Vp P.ξ (g mA) : ℝ) < 1 := by rw [hgm]; exact hlt
    exact_mod_cast this
  obtain ⟨η, hηg⟩ := hX p π U c O Vp hAC hCy P.ξ P.dist g₀ hlt₀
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
  have hlt' : untiltRingNorm Vp P.ξ (η mm) < 1 := by rw [hmm]; exact hlt₀
  obtain ⟨j, τ, hlift, hmk, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint Vp c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  refine ⟨j, τ, hA, hlift, fun a s hs => ⟨(hA _ a.2).1, ?_⟩⟩
  rw [hmk s, hηg a s hs, hg₀]
  rfl

end

end ChartLiftSupremum

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
