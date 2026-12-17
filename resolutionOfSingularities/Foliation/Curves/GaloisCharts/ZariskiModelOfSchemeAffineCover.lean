import Foliation.Curves.GaloisCharts.ChartsAndBridges
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Compat.Regularity.IntegrallyClosedVarietySpace
import Foliation.Compat.Algebra.SubalgebraSpectrum
import ResolutionCharZero.Coordinates.SmoothRegular

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity Foliation.Compat.Torification

universe u

namespace Foliation.Curves.GaloisCharts

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))

noncomputable def modelOnOwnFunctionField [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    letI := functionFieldAlgebra f
    FunctionFieldModel X k X.functionField :=
  letI := functionFieldAlgebra f
  { s := f, ft := inferInstance, qc := inferInstance, sep := inferInstance,
    φ := RingHom.id _, bij := Function.bijective_id, kcomp := fun _ => rfl }

theorem modelOnOwnFunctionField_pt_coe_eq_stalkImage [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (x : X) :
    letI := functionFieldAlgebra f
    ((modelOnOwnFunctionField f).stalkSubalgebra x : Set X.functionField) = stalkImage x := by
  let _ := functionFieldAlgebra f
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range]
  rfl

section Generic

variable {K : Type u} [Field K] [Algebra k K] (M : FunctionFieldModel X k K)

include M in
theorem exists_finset_forall_mem_uof : ∃ t : Finset X, ∀ x : X, ∃ i ∈ t, x ∈ AffineCharts.affineOpenNhd i := by
  have := M.qc
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace M.s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ((AffineCharts.affineOpenNhd x : X.Opens) : Set X))
    (fun x => (AffineCharts.affineOpenNhd x).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, AffineCharts.mem_affineOpenNhd y⟩)
  refine ⟨t, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨i, hi, hx⟩

noncomputable def affineCoverCentersOfScheme : Finset X := (exists_finset_forall_mem_uof M).choose

noncomputable def affineCoverCenterOfScheme (j : Fin (affineCoverCentersOfScheme M).card) : X := ((affineCoverCentersOfScheme M).equivFin.symm j : X)

noncomputable def affineCoverPiecesOfScheme : Fin (affineCoverCentersOfScheme M).card → Subalgebra k K :=
  fun j => AffineCharts.chartSubalgebra M (AffineCharts.affineOpenNhd (affineCoverCenterOfScheme M j)) (AffineCharts.genericPoint_mem (AffineCharts.mem_affineOpenNhd (affineCoverCenterOfScheme M j)))

theorem exists_mem_uof_affineCoverCenterOfScheme (x : X) : ∃ j, x ∈ AffineCharts.affineOpenNhd (affineCoverCenterOfScheme M j) := by
  obtain ⟨i, hi, hx⟩ := (exists_finset_forall_mem_uof M).choose_spec x
  refine ⟨(affineCoverCentersOfScheme M).equivFin ⟨i, hi⟩, ?_⟩
  simpa [affineCoverCenterOfScheme] using hx

theorem isLocalRingOfModel_affineCoverPiecesOfScheme_iff (R : Subalgebra k K) :
    IsLocalRingOfModel k (affineCoverPiecesOfScheme M) R ↔ ∃ x : X, R = M.stalkSubalgebra x := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  rw [GlobalStep.isLocalRingOfModel_iff_mem_spec]
  constructor
  · rintro ⟨j, hR⟩
    obtain ⟨x, -, rfl⟩ := AffineCharts.exists_eq_stalkSubalgebra_of_mem_spec M hB (AffineCharts.isAffineOpen_affineOpenNhd (affineCoverCenterOfScheme M j)) _ R hR
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, hx⟩ := exists_mem_uof_affineCoverCenterOfScheme M x
    exact ⟨j, AffineCharts.stalkSubalgebra_mem_spec_chartSubalgebra M hB (AffineCharts.isAffineOpen_affineOpenNhd (affineCoverCenterOfScheme M j)) x hx⟩

theorem isModelData_affineCoverPiecesOfScheme : IsModelData k (affineCoverPiecesOfScheme M) := by
  refine ⟨?_, fun j => ⟨AffineCharts.fg_chartSubalgebra M (AffineCharts.isAffineOpen_affineOpenNhd _) _, AffineCharts.spansFractionField_chartSubalgebra M (AffineCharts.isAffineOpen_affineOpenNhd _) _⟩⟩
  obtain ⟨j, -⟩ := exists_mem_uof_affineCoverCenterOfScheme M (genericPoint X)
  exact Fin.pos j

theorem isSeparatedModel_affineCoverPiecesOfScheme : IsSeparatedModel k (affineCoverPiecesOfScheme M) := by
  intro V hV R₁ R₂ h₁ h₂ d₁ d₂
  obtain ⟨x, rfl⟩ := (isLocalRingOfModel_affineCoverPiecesOfScheme_iff M R₁).1 h₁
  obtain ⟨y, rfl⟩ := (isLocalRingOfModel_affineCoverPiecesOfScheme_iff M R₂).1 h₂
  have e := eq_of_dominated_by_valuationRing k K X M x y (GlobalStep.subalgebraOfValuationSubring V hV) (GlobalStep.mem_or_inv_mem_subalgebraOfValuationSubring V hV)
    ((GlobalStep.ringDominates_iff_dominates (S := GlobalStep.subalgebraOfValuationSubring V hV)).1 d₁)
    ((GlobalStep.ringDominates_iff_dominates (S := GlobalStep.subalgebraOfValuationSubring V hV)).1 d₂)
  rw [e]

theorem isSmoothModel_affineCoverPiecesOfScheme_of_smooth (h : AlgebraicGeometry.Smooth M.s) : IsSmoothModel k (affineCoverPiecesOfScheme M) := by
  intro R hR
  obtain ⟨x, rfl⟩ := (isLocalRingOfModel_affineCoverPiecesOfScheme_iff M R).1 hR
  exact ((stalkRegularIntegrallyClosedIff k K X M x).1).1 (Hironaka.isRegularLocalRing_stalk_of_smooth' M.s h x)

end Generic

end Foliation.Curves.GaloisCharts
