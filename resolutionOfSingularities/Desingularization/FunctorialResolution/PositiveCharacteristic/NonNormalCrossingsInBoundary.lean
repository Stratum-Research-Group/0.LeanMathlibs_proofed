import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsInBoundary
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus_subset_boundary {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V := by
  intro x hx
  by_contra hxc
  apply hx
  obtain ⟨-, hgood, hsupp⟩ := V.admissible
  have hxI : x ∉ (V.ideal.support : Set V.variety.X) := fun h => hxc (hsupp h)
  obtain ⟨hreg, m, z, hz, hdim, hσ, -, -⟩ := hgood x
  let W : V.variety.X.Opens := ⟨(V.ideal.support : Set V.variety.X)ᶜ, V.ideal.support.isClosed.isOpen_compl⟩
  obtain ⟨U, hUaff, hxU, hUW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.variety.X.isBasis_affineOpens) (show x ∈ W from hxI)
  let U' : V.variety.X.affineOpens := ⟨U, hUaff⟩
  have htop : V.ideal.ideal U' = ⊤ := by
    have h1 := (U'.2.fromSpec_image_zeroLocus (V.ideal.ideal U' : Set Γ(V.variety.X, U'.1))).trans_subset
      (V.ideal.zeroLocus_inter_subset_supportSet U')
    have h2 : (U'.2.fromSpec '' PrimeSpectrum.zeroLocus (V.ideal.ideal U' : Set Γ(V.variety.X, U'.1))) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro y hy
      have hy1 := h1 hy
      have hyU : y ∈ (U'.1 : Set V.variety.X) := by
        obtain ⟨q, -, rfl⟩ := hy
        exact U'.2.range_fromSpec ▸ Set.mem_range_self q
      exact hUW hyU hy1
    exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.image_eq_empty.mp h2)
  refine ⟨hreg, m, z, hz, hdim, hσ, ⟨U', 1, hxU, one_mem _, by rw [htop, Ideal.span_singleton_one]⟩, ?_⟩
  intro x' _ hx'
  exact Set.mem_iUnion.mp (hsupp hx')

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsInBoundary
