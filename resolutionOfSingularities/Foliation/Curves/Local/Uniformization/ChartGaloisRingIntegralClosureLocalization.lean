import Foliation.Curves.Local.Uniformization.ChartEssEtaleInterHypothesesOfRingFacts
import Foliation.Curves.Local.Uniformization.ChartPolynomialLocalization
import Foliation.Curves.Local.Uniformization.IntegralClosureEssEtale
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.Algebra.EssentiallyEtaleRegular

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
variable [CharZero k]

theorem chartGaloisRingLeIntegralClosureLocalization_of_ringFacts (hstd : IsStandardFramedSetup K F) (c : TowerChart F T) (hc : c.IsTowerChart)
    (hreg : IsRegularLocalRing (chartLocalRing c))
    (hic : IsIntegrallyClosed (chartLocalRing c)) (hPK : ∀ z ∈ chartLocalRing c, z ∈ chartFunctionField c)
    (hfrac : ∀ z ∈ chartFunctionField c, ∃ a ∈ chartLocalRing c, ∃ b ∈ chartLocalRing c, b ≠ 0 ∧ z * b = a)
    (hPR : ∀ z ∈ chartLocalRing c, z ∈ c.stageRing T.numBlocks) (hKK : chartFunctionField c ≤ (chartGaloisField c).restrictScalars k)
    (hfin : FiniteDimensional (chartFunctionField c) (IntermediateField.extendScalars hKK))
    (hH : IsDominatedLocalSubring (c.stageRing T.numBlocks)) (hicR : IsIntegrallyClosed (c.stageRing T.numBlocks))
    (hind : Algebra.LocalIndEtale (chartLocalRing c) (chartRingAsLocalRingSubalgebra c hPR))
    (hKR : ∀ x ∈ chartGaloisField c, ∃ a ∈ c.stageRing T.numBlocks, ∃ b ∈ c.stageRing T.numBlocks, b ≠ 0 ∧ x * b = a)
    (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u}) :
    ∀ s ∈ chartGaloisField c, s ∈ c.stageRing T.numBlocks → ∃ a ∈ chartGaloisField c, ∃ b ∈ chartGaloisField c,
      IsIntegral (chartPolyRing c) a ∧ IsIntegral (chartPolyRing c) b ∧ b ≠ 0 ∧ ‖b‖ = 1 ∧ s * b = a := by
  classical
  let incl : chartLocalRing c →+* chartFunctionField c :=
    { toFun := fun p => ⟨p, hPK _ p.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (chartLocalRing c) (chartFunctionField c) := incl.toAlgebra
  have hinj : Function.Injective (algebraMap (chartLocalRing c) (chartFunctionField c)) := fun a b h =>
    Subtype.ext (congrArg (fun x : chartFunctionField c => (x : Ω)) h)
  have hfr : IsFractionRing (chartLocalRing c) (chartFunctionField c) := by
    refine ⟨fun ⟨p, hp⟩ => ?_, fun z => ?_, fun {x y} h => ⟨1, by simpa using hinj h⟩⟩
    · have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
      exact isUnit_iff_ne_zero.2 fun h0 => hp0 (hinj (by rw [h0, map_zero]))
    · obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfrac z z.2
      have hbnz : (⟨b, hb⟩ : chartLocalRing c) ∈ nonZeroDivisors (chartLocalRing c) :=
        mem_nonZeroDivisors_of_ne_zero fun h => hb0 (congrArg Subtype.val h)
      exact ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, hbnz⟩), Subtype.ext hz⟩
  have _ : IsScalarTower (chartLocalRing c) (chartFunctionField c) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra ℚ (chartLocalRing c) := ((algebraMap k (chartLocalRing c)).comp (algebraMap ℚ k)).toAlgebra
  let _ : IsLocalRing (c.stageRing T.numBlocks) := isLocalRing_of_isDominatedLocalSubring hH
  let _ : IsLocalRing (chartRingAsLocalRingSubalgebra c hPR) := (chartRingAsLocalRingSubalgebraEquiv c hPR).symm.isLocalRing
  have _ : IsIntegrallyClosed (chartRingAsLocalRingSubalgebra c hPR) := IsIntegrallyClosed.of_equiv (chartRingAsLocalRingSubalgebraEquiv c hPR).symm
  let Kt := IntermediateField.extendScalars hKK
  obtain ⟨hPR', ⟨nn, -, -, hS⟩, -⟩ :=
    essentiallyEtale_inter_of_localIndEtale_of_inertiaField (P := chartLocalRing c) (K := chartFunctionField c) (L := Ω) (chartRingAsLocalRingSubalgebra c hPR) hind Kt hKR
      Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular hE29 hE30

  obtain ⟨q, hqp, hq⟩ := exists_prime_chartPolyRing_norm_lt_one hstd hc
  let _ : Algebra (chartPolyRing c) (chartLocalRing c) := (Subalgebra.inclusion (chartPolyRing_le_chartLocalRing c)).toRingHom.toAlgebra
  have hloc := isLocalization_chartLocalRing hstd hc q hq
  have _ : IsScalarTower (chartPolyRing c) (chartLocalRing c) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hnq : ∀ m : q.primeCompl, ‖((m : chartPolyRing c) : Ω)‖ = 1 := fun m =>
    le_antisymm (norm_le_one_of_mem_chartPolyRing hstd hc _ (m : chartPolyRing c).2) (not_lt.1 fun h => m.2 ((hq _).2 h))
  have hmK : ∀ m : q.primeCompl, ((m : chartPolyRing c) : Ω) ∈ chartGaloisField c := fun m =>
    hKK (hPK _ (chartPolyRing_le_chartLocalRing c (m : chartPolyRing c).2))
  intro s hsK hsR
  have hsS : s ∈ subalgebraInterField (chartRingAsLocalRingSubalgebra c hPR) Kt := ⟨hsR, hsK⟩
  rw [← SetLike.mem_coe, hS] at hsS
  obtain ⟨a, ha, b, hb, hbn, hsb⟩ := hsS
  obtain ⟨hai, haK⟩ := Algebra.mem_integralClosureIn.1 ha
  obtain ⟨hbi, hbK⟩ := Algebra.mem_integralClosureIn.1 hb
  have hbR : b ∈ chartRingAsLocalRingSubalgebra c hPR := hPR' hb
  have hb1 : ‖b‖ = 1 := by
    have hnm : (⟨b, hbR⟩ : chartRingAsLocalRingSubalgebra c hPR) ∉ maximalIdeal (chartRingAsLocalRingSubalgebra c hPR) := fun h => hbn ⟨hb, hbR, h⟩
    have hu : IsUnit (⟨b, hbR⟩ : chartRingAsLocalRingSubalgebra c hPR) := by
      by_contra h; exact hnm ((mem_maximalIdeal _).2 h)
    have hu' : IsUnit (chartRingAsLocalRingSubalgebraEquiv c hPR ⟨b, hbR⟩) := hu.map _
    exact (isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH _).1 hu'
  obtain ⟨ma, hma⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl a hai
  obtain ⟨mb, hmb⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl b hbi
  have hsa : ∀ (m : q.primeCompl) (x : Ω), m • x = ((m : chartPolyRing c) : Ω) * x := fun _ _ => rfl
  rw [hsa] at hma hmb
  refine ⟨((mb : chartPolyRing c) : Ω) * (((ma : chartPolyRing c) : Ω) * a), mul_mem (hmK mb) (mul_mem (hmK ma) haK),
    ((ma : chartPolyRing c) : Ω) * (((mb : chartPolyRing c) : Ω) * b), mul_mem (hmK ma) (mul_mem (hmK mb) hbK),
    IsIntegral.mul (isIntegral_algebraMap (x := (mb : chartPolyRing c))) hma,
    IsIntegral.mul (isIntegral_algebraMap (x := (ma : chartPolyRing c))) hmb, ?_, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, norm_mul, norm_mul, hnq, hnq, hb1]; norm_num
  · rw [norm_mul, norm_mul, hnq, hnq, hb1]; norm_num
  · rw [← hsb]; ring

end Foliation.Curves.Local.Uniformization
