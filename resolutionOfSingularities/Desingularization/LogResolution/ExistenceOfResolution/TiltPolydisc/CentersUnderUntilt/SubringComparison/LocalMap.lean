import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.UniquePointOverOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniquePrimeOver
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.LocalMap
section
section
section
open IsLocalRing
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb)
  {S' B LL : Type u} [CommRing S'] [CommRing B] [Field LL] [Algebra B LL]
  (hinj : Function.Injective (algebraMap B LL)) (ψ : S' →+* B) (ιK : Kb →+* LL)
  (hin : ∀ x ∈ Rb, ∃ b : B, ιK x = algebraMap B LL b)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal : Rb →+* B where
  toFun x := Classical.choose (hin x x.2)
  map_one' := hinj (by
    rw [← Classical.choose_spec (hin _ (1 : Rb).2), map_one]; exact map_one ιK)
  map_mul' x y := hinj (by
    rw [← Classical.choose_spec (hin _ (x * y).2), map_mul, ← Classical.choose_spec (hin _ x.2),
      ← Classical.choose_spec (hin _ y.2)]
    exact map_mul ιK _ _)
  map_zero' := hinj (by
    rw [← Classical.choose_spec (hin _ (0 : Rb).2), map_zero]; exact map_zero ιK)
  map_add' x y := hinj (by
    rw [← Classical.choose_spec (hin _ (x + y).2), map_add, ← Classical.choose_spec (hin _ x.2),
      ← Classical.choose_spec (hin _ y.2)]
    exact map_add ιK _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.algebraMap_toLocal (x : Rb) : algebraMap B LL (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin x) = ιK x :=
  (Classical.choose_spec (hin x x.2)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal_eq {x : Rb} {b : B} (h : ιK x = algebraMap B LL b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin x = b :=
  hinj (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.algebraMap_toLocal, h])

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring : Subring B :=
  Subring.closure ({b | ∃ x ∈ Rb, ιK x = algebraMap B LL b} ∪ Set.range ψ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.le_adjoinedSubring : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin) ψ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK := by
  refine Subring.closure_mono ?_
  rintro b (⟨x, rfl⟩ | ⟨s, rfl⟩)
  · exact Or.inl ⟨x, x.2, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.algebraMap_toLocal Rb hinj ιK hin x).symm⟩
  · exact Or.inr ⟨s, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring_le : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin) ψ := by
  refine Subring.closure_mono ?_
  rintro b (⟨x, hx, hb⟩ | ⟨s, rfl⟩)
  · exact Or.inl ⟨⟨x, hx⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal_eq Rb hinj ιK hin hb⟩
  · exact Or.inr ⟨s, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_maximalIdeal_iff [IsLocalRing Rb] (x : Rb) : x ∈ maximalIdeal Rb ↔ (x : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_iff_isUnit Rb x]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_comap_iff [IsLocalRing Rb]
    (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK)) (hQp : Q.IsPrime)
    (hQ : ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK) (x : Kb), x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb → ιK x = algebraMap B LL (y : B) → y ∈ Q) (x : Rb) :
    (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin) ψ) ∈
      Q.comap (Subring.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.le_adjoinedSubring Rb hinj ψ ιK hin)) ↔ x ∈ maximalIdeal Rb := by
  rw [Ideal.mem_comap]
  constructor
  · intro h
    by_contra hx
    have hxu : IsUnit x := by rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hx; exact hx
    have hu' : IsUnit (Subring.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.le_adjoinedSubring Rb hinj ψ ιK hin)
        (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin) ψ)) := by
      obtain ⟨u, rfl⟩ := hxu
      refine ⟨⟨_, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin (↑u⁻¹ : Rb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.le_adjoinedSubring Rb hinj ψ ιK hin (Subring.subset_closure (Or.inl ⟨_, rfl⟩))⟩,
        ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        change _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin (u : Rb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin (↑u⁻¹ : Rb) = 1
        rw [← map_mul, Units.mul_inv, map_one]
      · apply Subtype.ext
        change _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin (↑u⁻¹ : Rb) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin (u : Rb) = 1
        rw [← map_mul, Units.inv_mul, map_one]
    exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu')
  · intro hx
    exact hQ _ (x : Kb) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_maximalIdeal_iff Rb x).1 hx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.algebraMap_toLocal Rb hinj ιK hin x).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_iff_mem_maximalIdeal [IsLocalRing Rb] [IsLocalRing B] (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.toLocal Rb hinj ιK hin) ψ)
    (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK)) (hQp : Q.IsPrime)
    (hQ : ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK) (x : Kb), x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb → ιK x = algebraMap B LL (y : B) → y ∈ Q)
    (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring Rb ψ ιK) : y ∈ Q ↔ (y : B) ∈ maximalIdeal B := by
  have h := hU _ (Ideal.comap_isPrime _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.mem_comap_iff Rb hinj ψ ιK hin Q hQp hQ)
    ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.adjoinedSubring_le Rb hinj ψ ιK hin y.2⟩
  rw [Ideal.mem_comap] at h
  exact h

end
end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.SubringComparison.LocalMap
