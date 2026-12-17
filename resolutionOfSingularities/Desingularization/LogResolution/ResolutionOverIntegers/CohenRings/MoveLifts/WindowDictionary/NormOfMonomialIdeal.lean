import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeminormOfMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RationalMixedCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace BoundaryMonomialIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem monomialGenerator_mem (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) {R : Subalgebra kb yy.A.K}
    (hR : R ∈ yy.A.F.X) : monomialGenerator yy b ∈ R := by
  classical
  obtain ⟨i, hi⟩ := yy.D.cover R hR
  have hXb : ∀ a, yy.ib (yy.tiltData.tiltCoord a) ∈ R := fun a => by
    have h := TiltFrameReduction.RationalModuloUnits.le_of_mem_spec hi (TiltFrameReduction.RationalModuloUnits.allCoords_mem (yy.D.etale i).1 (Sum.inl (Fin.cast yy.prod.r_eq.symm a)))
    change (yy.D.CA i).X _ ∈ R at h
    rwa [(yy.D.X_eq i).1, yy.prod.X_eq] at h
  unfold monomialGenerator
  rw [map_prod]
  exact prod_mem fun a _ => by rw [map_pow]; exact pow_mem (hXb a) _

theorem idealNorm_monomialIdeal_eq_seminorm (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (b : Fin yy.tiltData.r → ℕ) (z : TubeTiltPoint Vp yy.A) (ζ : yy.A.Point)
    (τP : TiltPoint Vp kb yy.tiltData.Kb) (hζ : ζ ∈ yy.A.F.tube yy.A.space) (hzw : LiesOverSeminormPoint z.1 ζ) (hτr : TiltPointRestriction.IsRestriction yy.ib z.1 τP) :
    yy.A.idealNorm (monomialIdeal yy b) ζ = τP.seminorm (∏ i, yy.tiltData.tiltCoord i ^ b i) := by
  classical
  set g : yy.tiltData.Kb := ∏ i, yy.tiltData.tiltCoord i ^ b i with hg
  have key : ∀ R ∈ yy.A.F.X, ζ.HasCenterOn R →
      yy.ib g ∈ monomialIdeal yy b R ∧ ∀ f ∈ monomialIdeal yy b R, ζ.v f ≤ ζ.v (yy.ib g) := by
    intro R hR hc
    have hgR : yy.ib g ∈ R := monomialGenerator_mem yy b hR
    refine ⟨Submodule.subset_span rfl, fun f hf => ?_⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [Subalgebra.smul_def, smul_eq_mul, show monomialGenerator yy b = yy.ib g from rfl, ζ.mul _ (hc.1 r.2) _ (hc.1 hgR)]
    exact mul_le_of_le_one_left (ζ.nonneg _) (hc.2 r r.2).1
  have hval : ζ.v (yy.ib g) = τP.seminorm g := by
    obtain ⟨-, hzv⟩ := hzw
    obtain ⟨hτR, hτη⟩ := hτr
    rw [hzv]
    unfold TiltPoint.seminorm
    by_cases hgm : g ∈ τP.R
    · have hg' : yy.ib g ∈ z.1.R := by rw [hτR] at hgm; exact hgm
      rw [dif_pos hg', dif_pos hgm, hτη g hgm hg']
    · have hg' : yy.ib g ∉ z.1.R := fun h => hgm (by rw [hτR]; exact h)
      rw [dif_neg hg', dif_neg hgm]
  obtain ⟨-, -, R0, hR0, hc0⟩ := hζ
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm _ _ ζ = _
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm
  rw [← hval]
  apply IsGreatest.csSup_eq
  refine ⟨⟨R0, hR0, hc0, _, (key R0 hR0 hc0).1, rfl⟩, ?_⟩
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  exact (key R hR hc).2 f hf

end

end BoundaryMonomialIdeal

theorem existsMonomialIdealMatching_of_admissible_of_normEq (hI : MonomialIdealIsAdmissiblePrincipal.{u}) (hV : MonomialNormEqLiftValue.{u}) : ExistsMonomialIdealMatching.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy2 aa haa
  obtain ⟨b, hb⟩ := yy2.monoPull aa haa
  obtain ⟨hQ, hR⟩ := hI p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy2.toTiltFrame b
  refine ⟨BoundaryMonomialIdeal.monomialIdeal yy2.toTiltFrame b, hQ, hR, fun ζ P hl => ?_⟩
  obtain ⟨hζ, hP, z, hzw, hzl⟩ := hl
  obtain ⟨P', τP, hPr, hτr, D, hD, hcorr⟩ := (yy2.lies_eq z ⟨P, hP⟩).1 hzl
  obtain ⟨jl, τ, hj, hτ, hc⟩ := hcorr
  rw [BoundaryMonomialIdeal.idealNorm_monomialIdeal_eq_seminorm yy2.toTiltFrame b z ζ τP hζ hzw hτr,
    hV p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy2.toTiltFrame aa haa b hb P hP P' D jl hPr hD hj,
    BoundaryMonomialIdeal.seminorm_monomial_eq_of_corresponds Vp yy2.tiltData D hD P' τP b ⟨jl, τ, hj, hτ, hc⟩]

theorem tiltMonomialIdealLiftsPrincipal_of_admissible_of_normEq (hI : MonomialIdealIsAdmissiblePrincipal.{u}) (hV : MonomialNormEqLiftValue.{u}) : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u} :=
  tiltMonomialIdealLiftsPrincipal_of_existsMatching (existsMonomialIdealMatching_of_admissible_of_normEq hI hV)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
