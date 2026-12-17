import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.IntegralClosureNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosureAndOneUnitsSup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.integralClosureInvariantOfNormBound_of_seminormPoint (V : PerfectCompleteValuation p O) (k : Type u) [CommRing k] [IsLocalRing k] (κ : Type u) [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ)
    (hPt : HomogeneousClosureOfNormBounds k) (hSup : SupOverOneUnitsUntiltField V) (hOf : SeminormPointLiftsToUntiltPoint k t κ p) : IntegralClosureInvariantOfNormBound V k κ hB := by
  intro hAC hF1 K _ _ _ jj F O' J hFp hSC hO' hinv hJ hcos hyp
  apply hPt K jj F O' J hO' hinv hJ hcos
  intro A L fl w hA hAinv hAO hfl hsum hw0 l hl
  have hw := hw0
  simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube, EquivariantBoundaryVariety.tube, Set.mem_ofPred_eq] at hw
  obtain ⟨hwX, hwπ, R, ⟨hR, hZ⟩, hcw⟩ := hw
  have hRX : R ∈ F.X := hO'.1 (hAO hR)
  have hwt : w ∈ F.tube F.X := by
    simp only [EquivariantBoundaryVariety.tube, Set.mem_ofPred_eq]
    exact ⟨hwX, hwπ, R, hRX, hcw⟩
  have hsmall : ∀ x : K, x ∈ R → x ∈ F.π R → w.v x < 1 := by
    intro x hxR hxπ
    refine ((hcw.2 _ hxR).2).2 ?_
    intro hU
    apply hZ
    have hmem : x ∈ Submodule.span R {f | ∃ R0 ∈ F.X, Dominates R R0 ∧ f ∈ F.π R0} := by
      apply Submodule.subset_span
      exact ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, hxπ⟩
    have h := Submodule.smul_mem _ (⟨x⁻¹, hU.2.2⟩ : R) hmem
    have hx0 : x ≠ 0 := hU.2.1
    simpa [pullback, spanIn, Subalgebra.smul_def, hx0] using h
  have hwp : w.v (p : K) < 1 := hsmall _ (Subalgebra.natCast_mem R p) (hFp ▸ F.pπ R hRX)
  have hwt' : ∀ i, w.v (algebraMap k K (t i)) < 1 := fun i =>
    hsmall _ (Subalgebra.algebraMap_mem R (t i)) (hSC R hRX i)
  obtain ⟨P, hPw⟩ := hOf K O V hAC hF1 jj F hFp w hwt hwp hwt'
  have hRP : ∀ l ∈ L, fl l ∈ P.R := fun l hl => hPw.1 ▸ hcw.1 (VarietyProperties.le_of_mem_spec hR (hfl l hl).1)
  rw [hPw.2 (fl l)]
  have hv : P.seminorm (fl l) = untiltFieldNorm V P.ξ (P.η ⟨fl l, hRP l hl⟩) := by
    rw [UntiltPoint.seminorm, dif_pos (hRP l hl)]
  rw [hv]
  by_contra hlt
  rw [not_le] at hlt
  have hI0 : 0 ≤ idealNorm O' J w := Real.sSup_nonneg (by rintro t ⟨R', -, -, f, -, rfl⟩; exact w.nonneg f)
  obtain ⟨r', hr1, hr2⟩ := exists_between hlt
  have hr0 : 0 ≤ r' := hI0.trans hr1.le
  classical
  let c : (Fin jj → ℤ) → UntiltField V P.ξ := fun l' => if h : fl l' ∈ P.R then P.η ⟨fl l', h⟩ else 0
  have hcl : c l = P.η ⟨fl l, hRP l hl⟩ := by simp only [c, dif_pos (hRP l hl)]
  obtain ⟨θ, hθ1, hθ⟩ := hSup hAC P.ξ P.dist jj L c l hl (⟨r', hr0⟩ : ℝ≥0)
    (by rw [hcl]; exact NNReal.coe_lt_coe.1 hr2)
  have hb := hyp A L fl P w θ hA hAinv hAO hfl hsum hPw hw0 hθ1 hRP
  have heq : ∑ l' ∈ L, ((∏ k, θ k ^ l' k : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) * c l' =
      ∑ l' ∈ L.attach, ((∏ k, θ k ^ l'.1 k : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) * P.η ⟨fl l'.1, hRP l'.1 l'.2⟩ := by
    rw [← Finset.sum_attach L]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [c, dif_pos (hRP x.1 x.2)]
  rw [heq] at hθ
  exact absurd ((NNReal.coe_lt_coe.2 hθ).trans_le hb) (not_lt.2 hr1.le)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
