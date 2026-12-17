import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LocalMaxForm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryIdealNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RestrictUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (comapBaseInclusion comapBaseInclusion_coe isUnitIn_comapBase_iff)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

noncomputable def restrictToBase {V : PerfectCompleteValuation p O} (Ph : UntiltPoint V Λ Kh tt) : UntiltPoint V Λ K tt where
  ξ := Ph.ξ
  dist := Ph.dist
  R := comapBase Ph.R
  η := Ph.η.comp (comapBaseInclusion (K := K) Ph.R).toRingHom
  ker x := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ph.ker, comapBaseInclusion_coe]
    exact not_congr (isUnitIn_comapBase_iff x.2)
  adm i := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]; exact Ph.adm i
  bdd c := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]; exact Ph.bdd c

theorem isImageUntiltPoint_restrictToBase {V : PerfectCompleteValuation p O} (Ph : UntiltPoint V Λ Kh tt) : IsImageUntiltPoint (restrictToBase (K := K) Ph) Ph :=
  ⟨rfl, fun _ => Iff.rfl, fun _ _ _ => rfl⟩

theorem isCentredAt_of_dominates_comapBase {V : PerfectCompleteValuation p O} {P : UntiltPoint V Λ K tt} {Ph : UntiltPoint V Λ Kh tt} (hq : IsImageUntiltPoint P Ph) {w : LocalSeminorm Λ K}
    {wh : LocalSeminorm Λ Kh} (hPw : P.LiesOver w) (hPhw : Ph.LiesOver wh) {R₁ : Subalgebra Λ K} {R'' : Subalgebra Λ Kh}
    (hc'' : wh.IsCentredAt R'') (hd : Dominates (comapBase R'') R₁) : w.IsCentredAt R₁ := by
  have hv : ∀ x : K, w.v x = wh.v (algebraMap K Kh x) := fun x => by rw [hPw.2, hPhw.2, seminorm_algebraMap_of_isImageUntiltPoint hq]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : algebraMap K Kh x ∈ wh.R := hc''.1 (hd.1 hx)
    rw [hPhw.1] at h1; rw [hPw.1]; exact (hq.2.1 x).mpr h1
  · obtain ⟨h1, h2⟩ := hc''.2 _ (hd.1 hx)
    rw [hv]
    refine ⟨h1, h2.trans ⟨fun hn hu => hn ?_, fun hn hu => ?_⟩⟩
    · exact (isUnitIn_comapBase_iff (hd.1 hx)).mpr ⟨hd.1 hx, hu.2.1, hd.1 hu.2.2⟩
    · have hxd : x ∈ nonUnitsIn (comapBase R'') := hd.2 ⟨hx, hn⟩
      exact hxd.2 ((isUnitIn_comapBase_iff (hd.1 hx)).mp hu)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
