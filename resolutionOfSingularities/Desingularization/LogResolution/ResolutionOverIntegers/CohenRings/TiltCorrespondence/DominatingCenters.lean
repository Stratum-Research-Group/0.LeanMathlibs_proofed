import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.IdealNormCoefficientSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DescendedNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem untiltFieldNorm_cast {V : PerfectCompleteValuation p O} {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) (y : UntiltField V ξ₁) :
    untiltFieldNorm V ξ₂ (cast (congrArg (UntiltField V) h) y) = untiltFieldNorm V ξ₁ y := by
  subst h
  rfl

theorem seminorm_algebraMap_of_isImageUntiltPoint {V : PerfectCompleteValuation p O} {P : UntiltPoint V Λ K tt} {Ph : UntiltPoint V Λ Kh tt} (hq : IsImageUntiltPoint P Ph) (x : K) :
    Ph.seminorm (algebraMap K Kh x) = P.seminorm x := by
  obtain ⟨h, hmem, hη⟩ := hq
  unfold UntiltPoint.seminorm
  by_cases hx : x ∈ P.R
  · rw [dif_pos ((hmem x).mp hx), dif_pos hx, hη x hx ((hmem x).mp hx), untiltFieldNorm_cast h]
  · rw [dif_neg (fun h' => hx ((hmem x).mpr h')), dif_neg hx]

theorem eq_of_isCentredAt_of_dominates (hPt : ValuativePointProperties Λ) {V : PerfectCompleteValuation p O} {X : PointSpace Λ K} (hX : IsNormalVariety X) {P : UntiltPoint V Λ K tt}
    {Ph : UntiltPoint V Λ Kh tt} (hq : IsImageUntiltPoint P Ph) {w : LocalSeminorm Λ K} {wh : LocalSeminorm Λ Kh} (hPw : P.LiesOver w) (hPhw : Ph.LiesOver wh)
    {R R₁ : Subalgebra Λ K} (hR : R ∈ X) (hR₁ : R₁ ∈ X) (hc : w.IsCentredAt R) {R'' : Subalgebra Λ Kh}
    (hc'' : wh.IsCentredAt R'') (hd : Dominates (comapBase R'') R₁) : R₁ = R := by
  have hv : ∀ x : K, w.v x = wh.v (algebraMap K Kh x) := fun x => by
    rw [hPw.2, hPhw.2, seminorm_algebraMap_of_isImageUntiltPoint hq]
  have hc₁ : w.IsCentredAt R₁ := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : algebraMap K Kh x ∈ wh.R := hc''.1 (hd.1 hx)
      rw [hPhw.1] at h1
      rw [hPw.1]
      exact (hq.2.1 x).mpr h1
    · obtain ⟨h1, h2⟩ := hc''.2 _ (hd.1 hx)
      rw [hv]
      refine ⟨h1, h2.trans ⟨fun hn hu => hn ?_, fun hn hu => ?_⟩⟩
      · exact ⟨hu.1 |> hd.1, fun h0 => hu.2.1 ((map_eq_zero_iff _ (algebraMap K Kh).injective).mp h0),
          by rw [← map_inv₀]; exact hd.1 hu.2.2⟩
      · have hxd : x ∈ nonUnitsIn (comapBase R'') := hd.2 ⟨hx, hn⟩
        apply hxd.2
        refine ⟨hd.1 hx, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩
        show algebraMap K Kh x⁻¹ ∈ R''
        rw [map_inv₀]
        exact hu.2.2
  exact hPt.cen_uniq hX hR₁ hR hc₁ hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
