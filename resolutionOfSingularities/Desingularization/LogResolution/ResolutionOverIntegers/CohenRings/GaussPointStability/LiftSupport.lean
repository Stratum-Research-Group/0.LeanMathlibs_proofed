import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TranscendentalUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.spanIn_subset {k L : Type u} [CommRing k] [Field L] [Algebra k L] (R : Subalgebra k L) (S : Set L)
    (hS : S ⊆ (R : Set L)) : spanIn R S ⊆ (R : Set L) := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => exact R.mul_mem a.2 hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.subset_of_isCoherentIdeal {k L : Type u} [CommRing k] [Field L] [Algebra k L] {W : PointSpace k L} {J : IdealSheaf k L}
    (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) : ∀ R ∈ W, J R ⊆ (R : Set L) := by
  intro R hR
  obtain ⟨⟨s, -, -, hch, hWe⟩, -⟩ := hW
  rw [hWe] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) (hWe ▸ Set.subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  obtain ⟨q, -, rfl⟩ := hRA
  exact spanIn_subset _ S (fun x hx => Algebra.subset_adjoin (Or.inl (hSA hx)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.idealPow_subset {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} {I : IdealSheaf k L}
    (h : I R ⊆ (R : Set L)) (n : ℕ) : idealPow I n R ⊆ (R : Set L) := by
  have h1 : Submodule.span R (I R) ≤ 1 :=
    Submodule.span_le.mpr (fun x hx => Submodule.mem_one.mpr ⟨⟨x, h hx⟩, rfl⟩)
  have h2 : (Submodule.span R (I R)) ^ n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih h1).trans (by simp)
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp (h2 hx)
  exact y.2

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.isUnitIn_liftSupport_of_liftSpecialization_ne_zero {P : UntiltPoint V k K' tΛ} [IsDomain (UntiltRing V P.ξ)] {T : K''} {hT : Transcendental K' T} {t : UntiltField V P.ξ}
    {x : K''} (hx : x ∈ extensionSubalgebra P T hT t) (h : extensionHom P T hT t ⟨x, hx⟩ ≠ 0) : IsUnitIn (extensionSubalgebra P T hT t) x := by
  by_contra hn
  exact h ((extensionHom_eq_zero_iff_not_isUnitIn P T hT t ⟨x, hx⟩).mpr hn)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.isLocalSubalgebra_liftSupport (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ) :
    IsLocalSubalgebra (extensionSubalgebra P T hT t) := by
  intro x hx
  by_cases h : extensionHom P T hT t ⟨x, hx⟩ = 0
  · right
    have h1 : (1 - x) ∈ extensionSubalgebra P T hT t := (extensionSubalgebra P T hT t).sub_mem (extensionSubalgebra P T hT t).one_mem hx
    apply isUnitIn_liftSupport_of_liftSpecialization_ne_zero h1
    have e : (⟨1 - x, h1⟩ : extensionSubalgebra P T hT t) = 1 - ⟨x, hx⟩ := rfl
    rw [e, map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · left
    exact isUnitIn_liftSupport_of_liftSpecialization_ne_zero hx h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.isUnitIn_liftSupport_of_ne_zero (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) {t : UntiltField V P.ξ}
    (ht : t ≠ 0) : IsUnitIn (extensionSubalgebra P T hT t) T :=
  isUnitIn_liftSupport_of_liftSpecialization_ne_zero (element_mem_extensionSubalgebra P T hT t) (by rw [extensionHom_element]; exact ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.isUnitIn_liftSupport_algebraMap (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    {d : K'} (hd : IsUnitIn P.R d) : IsUnitIn (extensionSubalgebra P T hT t) (algebraMap K' K'' d) := by
  refine ⟨algebraMap_mem_extensionSubalgebra P T hT t hd.1, by simpa using hd.2.1, ?_⟩
  rw [← map_inv₀]
  exact algebraMap_mem_extensionSubalgebra P T hT t hd.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.polynomialMap_mem_liftSupport (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    (g : P.R[X]) : evalAtElement P T g ∈ extensionSubalgebra P T hT t :=
  mem_extensionSubalgebra_iff.mpr ⟨algebraMap P.R[X] (evalLocalization P t) g, by simp only [liftEvalAtElement, IsLocalization.lift_eq]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.liftSpecialization_polynomialMap (P : UntiltPoint V k K' tΛ) [IsDomain (UntiltRing V P.ξ)] (T : K'') (hT : Transcendental K' T) (t : UntiltField V P.ξ)
    (g : P.R[X]) : extensionHom P T hT t ⟨_, polynomialMap_mem_liftSupport P T hT t g⟩ = evalAtPoint P t g := by
  show liftEvalAtPoint P t (preimage _) = _
  rw [preimage_eq_of_liftEvalAtElement_eq _ (algebraMap P.R[X] (evalLocalization P t) g) (by simp only [liftEvalAtElement, IsLocalization.lift_eq])]
  simp only [liftEvalAtPoint, IsLocalization.lift_eq]
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
