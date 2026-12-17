import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeChartTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.StableBlowupLogLiftCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.prod_pow_mem_gradedPiece_sum_single {n : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} (X : FrameOverBase F₀ n L) (e : Fin n → ℕ) (s : Finset (Fin n)) :
    ∏ l ∈ s, X.v l ^ e l ∈ X.F.G.pc (∑ l ∈ s, (e l : ℤ) • Pi.single l (1 : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using X.F.G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact X.F.G.mul _ _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.pow_mem_piece X.F.G (X.degv a) (e a)) ih

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.algebraMap_mul_prod_pow_mem_gradedPiece {n : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} (X : FrameOverBase F₀ n L) (c : K) (e : Fin n → ℕ) :
    algebraMap K L c * ∏ l, X.v l ^ e l ∈ X.F.G.pc (fun l => (e l : ℤ)) := by
  have h := X.F.G.mul _ _ _ _ (X.deg0 c) (prod_pow_mem_gradedPiece_sum_single X e Finset.univ)
  rwa [zero_add, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.sum_smul_single_one_eq] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.prod_pow_ne_zero {n : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} (X : FrameOverBase F₀ n L) (e : Fin n → ℕ) :
    ∏ l, X.v l ^ e l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (X.indep.ne_zero l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.exists_monomial_ratio_of_mem_gradedPiece {n : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} (X : FrameOverBase F₀ n L) (d : Fin n → ℤ) (f : L)
    (hf : f ∈ X.F.G.pc d) : ∃ (b : K) (e₁ e₂ : Fin n → ℕ), (∀ l, (e₁ l : ℤ) - e₂ l = d l) ∧
      f * ∏ l, X.v l ^ e₂ l = algebraMap K L b * ∏ l, X.v l ^ e₁ l := by
  classical
  by_cases hf0 : f = 0
  · refine ⟨0, fun l => (d l).toNat, fun l => (-d l).toNat, fun l => by simp, by simp [hf0]⟩
  have hfm : f ∈ IntermediateField.adjoin K (Set.range X.v) := by rw [X.gen]; trivial
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 hfm
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  change f = MvPolynomial.aeval X.v P / MvPolynomial.aeval X.v Q at hrs
  have hs0 : MvPolynomial.aeval X.v Q ≠ 0 := fun h => hf0 (by rw [hrs, h, div_zero])
  have hfs : f * MvPolynomial.aeval X.v Q = MvPolynomial.aeval X.v P := by
    rw [hrs, div_mul_cancel₀ _ hs0]
  have hQ0 : Q ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hfs
  set toZ : (Fin n →₀ ℕ) → (Fin n → ℤ) := fun e l => (e l : ℤ) with htoZ
  have hinj : ∀ e e' : Fin n →₀ ℕ, toZ e = toZ e' → e = e' := fun e e' h => by
    ext l; have := congrFun h l; simp only [htoZ] at this; exact_mod_cast this
  set qt : (Fin n →₀ ℕ) → L := fun e => algebraMap K L (Q.coeff e) * ∏ l, X.v l ^ e l with hqt
  set pt : (Fin n →₀ ℕ) → L := fun e => algebraMap K L (P.coeff e) * ∏ l, X.v l ^ e l with hpt
  set W : Finset (Fin n → ℤ) := Q.support.image (fun e => toZ e + d) ∪ P.support.image toZ with hW
  set z : (Fin n → ℤ) → L := fun w => ∑ e ∈ Q.support with toZ e + d = w, qt e * f -
    ∑ e ∈ P.support with toZ e = w, pt e with hz
  have hzmem : ∀ w ∈ W, z w ∈ X.F.G.pc w := by
    intro w _
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun e he => ?_) (Submodule.sum_mem _ fun e he => ?_)
    · rw [← (Finset.mem_filter.1 he).2]
      exact X.F.G.mul _ _ _ _ (algebraMap_mul_prod_pow_mem_gradedPiece X _ _) hf
    · rw [← (Finset.mem_filter.1 he).2]; exact algebraMap_mul_prod_pow_mem_gradedPiece X _ _
  have hzsum : ∑ w ∈ W, z w = 0 := by
    simp only [hz, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun e => toZ e + d)
        (fun e he => Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
      Finset.sum_fiberwise_of_maps_to (g := toZ)
        (fun e he => Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))]
    rw [← Finset.sum_mul, mul_comm, hfs, sub_self]
  have hz0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.eq_zero_of_sum_eq_zero_of_mem_piece X.F.G W z hzmem hzsum
  obtain ⟨e₀, he₀⟩ : Q.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (fun h => hQ0 (MvPolynomial.support_eq_empty.1 h))
  set w₀ := toZ e₀ + d with hw₀
  have hw₀W : w₀ ∈ W := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀)
  have hzw := hz0 w₀ hw₀W
  simp only [hz] at hzw
  have hq : ∑ e ∈ Q.support with toZ e + d = w₀, qt e * f = qt e₀ * f := by
    refine Finset.sum_eq_single e₀ (fun e he hne => ?_) (fun h => absurd (Finset.mem_filter.2 ⟨he₀, hw₀.symm⟩) h)
    exact absurd (hinj _ _ (add_right_cancel (Finset.mem_filter.1 he).2)) hne
  set E : Fin n → ℕ := fun l => (w₀ l).toNat with hE
  have hp : ∑ e ∈ P.support with toZ e = w₀, pt e =
      algebraMap K L (∑ e ∈ P.support with toZ e = w₀, P.coeff e) * ∏ l, X.v l ^ E l := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have h2 := (Finset.mem_filter.1 he).2
    have : ∀ l, e l = E l := fun l => by
      have := congrFun h2 l; simp only [htoZ] at this; simp only [hE, ← this, Int.toNat_natCast]
    simp only [hpt, this]
  rw [hq, hp, sub_eq_zero] at hzw
  have hq0 : Q.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.1 he₀
  set c := ∑ e ∈ P.support with toZ e = w₀, P.coeff e with hc
  have hlhs : qt e₀ * f ≠ 0 := mul_ne_zero (mul_ne_zero
    ((map_ne_zero _).2 hq0) (prod_pow_ne_zero X _)) hf0
  have hc0 : c ≠ 0 := fun h => hlhs (by rw [hzw, h, map_zero, zero_mul])
  obtain ⟨e₁, he₁, he₁w⟩ : ∃ e ∈ P.support, toZ e = w₀ := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    exact hc0 (Finset.sum_eq_zero fun e he => absurd (Finset.mem_filter.1 he).2 (hne e (Finset.mem_filter.1 he).1))
  refine ⟨c / Q.coeff e₀, E, ⇑e₀, fun l => ?_, ?_⟩
  · have h1 := congrFun he₁w l
    simp only [htoZ] at h1
    have h3 : 0 ≤ w₀ l := by rw [← h1]; exact Int.natCast_nonneg _
    show ((w₀ l).toNat : ℤ) - e₀ l = d l
    rw [Int.toNat_of_nonneg h3, hw₀]; simp only [htoZ, Pi.add_apply]; ring
  · have hq' : algebraMap K L (Q.coeff e₀) ≠ 0 := (map_ne_zero _).2 hq0
    simp only [hqt] at hzw
    rw [map_div₀]
    field_simp
    rw [← hzw]; ring

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower.cubeTower_gradedPieces_monomial {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K}
    (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GradedPiecesAreMonomialMultiples T i := by
  intro d f hf
  exact exists_monomial_ratio_of_mem_gradedPiece (T.X' (i+1)) d f hf

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.CubeChartTower
