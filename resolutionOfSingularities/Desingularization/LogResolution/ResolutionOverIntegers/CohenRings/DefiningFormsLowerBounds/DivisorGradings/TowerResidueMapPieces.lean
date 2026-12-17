import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLaurentMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.towerResidueMap_coordinate_eq_torusCoordinates (i : Fin D.j) : D.xm.ρ ⟨D.ym.T i, (isUnitIn_towerGenericPoint_coordinate D i).1⟩ = D.XT.torusCoordinates D.j i := by
  obtain ⟨_, h⟩ := exists_towerResidueMap_coordinate_eq_torusCoordinates D i
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.exists_mem_towerGenericPoint_residueMap_mem_piece {RY : Subalgebra Λ D.S.KY} (hle : RY ≤ D.S.e.η)
    (hR : ∀ y ∈ RY, ∃ hy : y ∈ D.ym.η, D.ym.ρ ⟨y, hy⟩ ∈ D.xm.η) {m : Fin D.j → ℤ} {z : D.H.K}
    (hz : z ∈ mulMonomialSubmodule (imageInResidueField D.ym.η D.ym.ρ RY) D.ym.T m) :
    ∃ h : z ∈ D.xm.η, D.xm.ρ ⟨z, h⟩ ∈ (D.XT.FX D.j).G.pc m := by
  obtain ⟨c, hc, rfl⟩ := mem_mulMonomialSubmodule.1 hz
  obtain ⟨y, hy, hyc⟩ := hc
  have hy' : (y : D.S.KY) ∈ RY := hy
  obtain ⟨h1, h2⟩ := hR y hy'
  have h2' : c ∈ D.xm.η := by rw [← hyc]; exact h2
  have hw0 : D.xm.ρ ⟨c, h2'⟩ ∈ (D.XT.FX D.j).G.pc 0 := by
    have : (⟨c, h2'⟩ : D.xm.η) = ⟨D.ym.ρ ⟨y, h1⟩, h2⟩ :=
      Subtype.ext (by show c = D.ym.ρ ⟨y, h1⟩; rw [← hyc]; rfl)
    rw [this]; exact towerResidueMap_mem_piece_zero D (hle hy') h1 h2
  obtain ⟨h3, e3⟩ := map_laurentMonomial D.xm.ρ (isUnitIn_towerGenericPoint_coordinate D) m
  have hm : c * laurentMonomial D.ym.T m ∈ D.xm.η := D.xm.η.mul_mem h2' h3
  refine ⟨hm, ?_⟩
  have : (⟨_, hm⟩ : D.xm.η) = ⟨c, h2'⟩ * ⟨_, h3⟩ := rfl
  rw [this, map_mul, e3]
  have e4 : (fun i => D.xm.ρ ⟨D.ym.T i, (isUnitIn_towerGenericPoint_coordinate D i).1⟩) = D.XT.torusCoordinates D.j := funext (towerResidueMap_coordinate_eq_torusCoordinates D)
  rw [e4]
  simpa using (D.XT.FX D.j).G.mul _ _ _ _ hw0 (laurentMonomial_mem_piece _ (torusCoordinates_mem_piece_single D.XT D.j) m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.towerResidueMap_mem_piece (l : Fin D.j → ℤ) (x : D.xm.η) (hx : (x : D.H.K) ∈ D.H.F.G.pc l) :
    D.xm.ρ x ∈ (D.XT.FX D.j).G.pc l := by
  classical
  obtain ⟨RY, hRY, hRYle, hloc⟩ := D.ym.imm D.xm.η D.xm.mem D.xm.off
  set B₀ := imageInResidueField D.ym.η D.ym.ρ RY with hB₀
  have hgen : {z | ∃ y : D.ym.η, (y : D.S.KY) ∈ RY ∧ z = D.ym.ρ y} = (B₀ : Set D.H.K) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [hgen] at hloc
  have hR : ∀ y ∈ RY, ∃ hy : y ∈ D.ym.η, D.ym.ρ ⟨y, hy⟩ ∈ D.xm.η := fun y hy =>
    ⟨hRYle hy, hloc.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨⟨y, hRYle hy⟩, hy, rfl⟩)))⟩
  have hle := le_pointData_genericPoint_of_residueMap_mem D hRY hR
  have hB0 : ∀ b ∈ B₀, b ∈ D.H.F.G.pc 0 := by
    rintro b ⟨y, -, rfl⟩; exact D.ym.deg0 y
  have ht0 := D.ym.Tne
  obtain ⟨a, ha, b, hb, hbu, hxab⟩ := hloc.2 x x.2
  have hwb : (x : D.H.K) * b = a := by rw [hxab]; field_simp [hbu.2.1]
  obtain ⟨f, hf, hfb, hfw⟩ := exists_decomposition_mul_mem_of_mul_eq D.H.F.G (mulMonomialSubmodule B₀ D.ym.T) (mulMonomialSubmodule_le_piece D.H.F.G hB0 D.ym.Thom) hx
    (mem_iSup_mulMonomialSubmodule_of_mem_adjoin ht0 ha) (mem_iSup_mulMonomialSubmodule_of_mem_adjoin ht0 hb) hwb
  let F : (Fin D.j → ℤ) → D.xm.η := fun m => ⟨f m, (exists_mem_towerGenericPoint_residueMap_mem_piece D hle hR (hf m)).1⟩
  have hbsum : (⟨b, hbu.1⟩ : D.xm.η) = ∑ m ∈ f.support, F m := by
    apply Subtype.ext
    have : ((∑ m ∈ f.support, F m : D.xm.η) : D.H.K) = ∑ m ∈ f.support, f m := by simp [F]
    rw [this]; exact hfb.symm
  have hbne : D.xm.ρ ⟨b, hbu.1⟩ ≠ 0 := fun h0 => (D.xm.ker _).1 h0 hbu
  obtain ⟨m, -, hm⟩ : ∃ m ∈ f.support, D.xm.ρ (F m) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [hbsum, map_sum, Finset.sum_eq_zero hall] at hbne
    exact hbne rfl
  obtain ⟨h1, hw1⟩ := exists_mem_towerGenericPoint_residueMap_mem_piece D hle hR (hf m)
  obtain ⟨h2, hw2⟩ := exists_mem_towerGenericPoint_residueMap_mem_piece D hle hR (hfw m)
  have e1 : D.xm.ρ x * D.xm.ρ (F m) = D.xm.ρ ⟨_, h2⟩ := by rw [← map_mul]; rfl
  have e2 : D.xm.ρ x = D.xm.ρ ⟨_, h2⟩ * (D.xm.ρ (F m))⁻¹ := by
    rw [← e1, mul_assoc, mul_inv_cancel₀ hm, mul_one]
  rw [e2]
  have := (D.XT.FX D.j).G.mul _ _ _ _ hw2 ((D.XT.FX D.j).G.inv _ _ hw1)
  simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
