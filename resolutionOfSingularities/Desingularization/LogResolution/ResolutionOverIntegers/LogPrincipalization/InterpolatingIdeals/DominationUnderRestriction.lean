import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeChartOfValuedField
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeTowerRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.SymmetricAlgebraProjection
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.DominatingRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem restrict_eq_comap (R : Subalgebra k K') : comapBase (K := K) R = R.comap (IsScalarTower.toAlgHom k K K') := rfl

theorem exists_mem_spec_dominates_restrict_localizationAt (A : Subalgebra k K) (B : Subalgebra k K') (hAB : ∀ a ∈ A, algebraMap K K' a ∈ B)
    (P : Ideal B) (hP : P.IsPrime) : ∃ R ∈ spec A, Dominates (comapBase (K := K) (localizationAt B P)) R := by
  let φ : A →ₐ[k] B :=
    ((IsScalarTower.toAlgHom k K K').comp A.val).codRestrict B (fun a => by
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, IsScalarTower.coe_toAlgHom']; exact hAB _ a.2)
  have hmap : ∀ x : A, algebraMap K K' (x : K) = ((φ x : B) : K') := fun x => by
    simp [φ, IsScalarTower.coe_toAlgHom']
  have := hP
  exact ⟨_, ⟨P.comap φ, Ideal.comap_isPrime _ _, rfl⟩, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientLocalization.dominates_comapBase_localizationAt φ hmap P⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) :
    ∃ R₁ ∈ W, Dominates R R₁ := by
  obtain ⟨R₁, h1, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₁, h1, hd⟩

theorem exists_dominates_of_isModel {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hW : F.IsBlowupModel W) {R : Subalgebra k K} (h : R ∈ W) :
    ∃ R₀ ∈ F.X, Dominates R R₀ := by
  obtain ⟨J, -, rfl⟩ := hW
  exact exists_dominates_of_mem_normalizedBlowup h

theorem mem_normalize {X : Subalgebra k K} {x : K} (hx : x ∈ X) : x ∈ normalization X :=
  Algebra.subset_adjoin (show IsIntegral X x from isIntegral_algebraMap (x := (⟨x, hx⟩ : X)))

theorem isLoc_of_mem_spec [FaithfulSMul k K] {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalSubalgebra R := by
  obtain ⟨P, hP, rfl⟩ := h
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP

theorem eq_of_dominates_of_mem_space [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {S : Subalgebra k K} (hS : IsLocalSubalgebra S)
    {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ F.X) (h2 : R₂ ∈ F.X) (d1 : Dominates S R₁) (d2 : Dominates S R₂) :
    R₁ = R₂ := by
  have : IsLocalRing S := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff).1 hS
  exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.eq_of_isSeparatedSpace_of_dominates (U := F.X) F.var.2 S h1 h2 d1 d2

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem dominates_restrict {S₁ S₂ : Subalgebra k K'} (h : Dominates S₁ S₂) :
    Dominates (comapBase (K := K) S₁) (comapBase (K := K) S₂) :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.dominates_comap (IsScalarTower.toAlgHom k K K') h

theorem algebraMap_mem_mapToExtensionField {A : Subalgebra k K} {a : K} (ha : a ∈ A) : algebraMap K K' a ∈ mapToExtensionField (K' := K') A :=
  Subalgebra.mem_map.2 ⟨a, ha, by rw [IsScalarTower.coe_toAlgHom']⟩

theorem exists_mem_dominates_comapBase_of_mem_prodAffineSpace {X : PointSpace k K} {l : ℕ} {v : Fin l → K'} {Rt : Subalgebra k K'} (h : Rt ∈ prodAffineSpace X v) :
    ∃ R ∈ X, Dominates (comapBase (K := K) Rt) R := by
  obtain ⟨A, -, hAX, P, hP, rfl⟩ := h
  obtain ⟨R, hR, hd2⟩ := exists_mem_spec_dominates_restrict_localizationAt A _ (fun a ha => Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField ha))) P hP
  exact ⟨R, hAX hR, hd2⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isLoc_of_isModel [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (hW : F.IsBlowupModel W)
    {R : Subalgebra k K} (h : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨_, _, _, _, _, _, _, hsp, _⟩ := h
  exact isLoc_of_mem_spec hsp

theorem isLoc_of_mem_normalizedBlowup [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) :
    IsLocalSubalgebra R := by
  obtain ⟨_, _, _, _, _, _, _, hsp, _⟩ := h
  exact isLoc_of_mem_spec hsp

theorem mem_rad_of_mem_spanIn_singleton {R : Subalgebra k K} {m x : K} (hm : m ∈ R) (hx : x ∈ spanIn R {m}) : x ∈ radicalIn R {m} := by
  refine ⟨?_, 1, by rw [pow_one]; exact hx⟩
  obtain ⟨r, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_spanIn_singleton.1 hx
  rw [← hr]; exact R.mul_mem r.2 hm

theorem faithfulSMul_of_isScalarTower {L : Type u} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FaithfulSMul k K] : FaithfulSMul k L := by
  rw [faithfulSMul_iff_algebraMap_injective] at *
  rw [IsScalarTower.algebraMap_eq k K L]
  exact (algebraMap K L).injective.comp ‹_›

end

section
variable {k K L M : Type u} [CommRing k] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Algebra k M]
  [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] [IsScalarTower k K L] [IsScalarTower k L M]
  [IsScalarTower k K M]

theorem restrict_restrict (R : Subalgebra k M) : comapBase (K := K) (comapBase (K := L) R) = comapBase (K := K) R := by
  ext x
  rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_comapBase, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_comapBase, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower.mem_comapBase,
    ← IsScalarTower.algebraMap_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.DominatingRestriction
