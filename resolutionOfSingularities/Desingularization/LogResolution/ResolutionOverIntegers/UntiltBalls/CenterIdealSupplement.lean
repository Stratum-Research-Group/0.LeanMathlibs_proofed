import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingOfQuasiRegular
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdealSupplement
section

open IsLocalRing

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.toCotangent_mul_eq_residue_smul {L : Type*} [CommRing L] [IsLocalRing L] (a h : L) (ha : a ∈ maximalIdeal L)
    (hah : a * h ∈ maximalIdeal L) :
    (maximalIdeal L).toCotangent ⟨a * h, hah⟩ =
      algebraMap L (ResidueField L) h • (maximalIdeal L).toCotangent ⟨a, ha⟩ := by
  have h1 : (⟨a * h, hah⟩ : maximalIdeal L) = h • (⟨a, ha⟩ : maximalIdeal L) :=
    Subtype.ext (by simp [mul_comm])
  rw [algebraMap_smul, h1, map_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.equation_eq_sub_coord_mul_of_exponent_ne_zero (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {i0 : Fin n} (hα : C.α i0 ≠ 0) :
    C.equation p = (p : S) - C.coord i0 * (C.coord i0 ^ (C.α i0 - 1) * (∏ i ∈ Finset.univ.erase i0, C.coord i ^ C.α i) * C.g) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  congr 1
  have : C.α i0 = (C.α i0 - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hα)).symm
  conv_lhs => rw [this, pow_succ]
  ring

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdealSupplement
