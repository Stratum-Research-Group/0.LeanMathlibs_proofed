import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TaylorExpansionComparison
open MvPowerSeries Topology
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j)

noncomputable abbrev taylorValuationRing : Subring (bounded (Fin n ⊕ Fin n') P) := seriesValuationRing (structureMapRing T) (comparisonMapField T)

noncomputable def seriesAlgebra : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_subalgebra : (seriesAlgebra T : Set P) = T.ambientAlgebra := rfl

lemma subalgebra_le {y : P} (hy : y ∈ seriesAlgebra T) : y ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring :=
    Subring.closure_le.2 (by
      rintro y (hy | ⟨g, rfl⟩)
      · exact T.le₂ hy
      · exact T.L_le g)
  exact Subring.topologicalClosure_minimal _ h1 T.closed hy

noncomputable def valuationRingToRing : bounded (Fin j) P →+* taylorValuationRing T :=
  RingHom.codRestrict (structureMapRing T) (taylorValuationRing T) fun c => integerSubring_le _ _ (coordinateChange_mem _ _ c)

lemma coe_inclusion_integers (c : bounded (Fin j) P) : (valuationRingToRing T c : bounded (Fin n ⊕ Fin n') P) = structureMapRing T c := rfl

section
variable (hTay : Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p)
include hTay

lemma ringHom_mem_subring {y : P} (hy : y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) :
    ∃ hK : y ∈ T.KK, comparisonMapRing T ⟨y, hK⟩ ∈ baseRing (structureMapRing T) (comparisonMapField T) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, rfl⟩
    · refine ⟨T.le₂ hx, ?_⟩
      have : comparisonMapRing T ⟨x, T.le₂ hx⟩ = structureMapRing T (taylorExpansionValuationRing T hTay ⟨x, hx⟩) := Subtype.ext (by
        rw [coe_ringHom, coe_sectionHom, coe_taylorExpansion]; exact maps_compatible T hTay ⟨x, hx⟩)
      rw [this]; exact coordinateChange_mem _ _ _
    · exact ⟨T.L_le g, correctionMap_mem _ _ g⟩
  | zero =>
    refine ⟨T.KK.zero_mem, ?_⟩
    have : (⟨0, T.KK.zero_mem⟩ : T.KK) = 0 := rfl
    rw [this, map_zero]; exact (baseRing _ _).zero_mem
  | one =>
    refine ⟨T.KK.one_mem, ?_⟩
    have : (⟨1, T.KK.one_mem⟩ : T.KK) = 1 := rfl
    rw [this, map_one]; exact (baseRing _ _).one_mem
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨T.KK.add_mem hx1 hy1, ?_⟩
    have : (⟨x + y, T.KK.add_mem hx1 hy1⟩ : T.KK) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    rw [this, map_add]; exact (baseRing _ _).add_mem hx2 hy2
  | neg x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨T.KK.neg_mem hx1, ?_⟩
    have : (⟨-x, T.KK.neg_mem hx1⟩ : T.KK) = -⟨x, hx1⟩ := rfl
    rw [this, map_neg]; exact (baseRing _ _).neg_mem hx2
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨T.KK.mul_mem hx1 hy1, ?_⟩
    have : (⟨x * y, T.KK.mul_mem hx1 hy1⟩ : T.KK) = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
    rw [this, map_mul]; exact (baseRing _ _).mul_mem hx2 hy2

lemma ringHom_mem_valuationRing {y : P} (hy : y ∈ seriesAlgebra T) : comparisonMapRing T ⟨y, subalgebra_le T hy⟩ ∈ taylorValuationRing T := by
  show _ ∈ closure (baseRing (structureMapRing T) (comparisonMapField T) : Set (bounded (Fin n ⊕ Fin n') P))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hy' : y ∈ closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P) := hy
  obtain ⟨y', hy'1, hd⟩ := Metric.mem_closure_iff.1 hy' ε hε
  obtain ⟨hK, hR⟩ := ringHom_mem_subring T hTay hy'1
  refine ⟨_, hR, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc _ ≤ ‖((⟨y, subalgebra_le T hy⟩ - ⟨y', hK⟩ : T.KK) : P)‖ := norm_ringHom_le _ _
    _ = dist y y' := (dist_eq_norm _ _).symm
    _ < ε := hd

noncomputable def algebraToRing : seriesAlgebra T →+* taylorValuationRing T where
  toFun y := ⟨comparisonMapRing T ⟨y, subalgebra_le T y.2⟩, ringHom_mem_valuationRing T hTay y.2⟩
  map_one' := Subtype.ext (map_one (comparisonMapRing T))
  map_mul' x y := Subtype.ext (map_mul (comparisonMapRing T) ⟨x, subalgebra_le T x.2⟩ ⟨y, subalgebra_le T y.2⟩)
  map_zero' := Subtype.ext (map_zero (comparisonMapRing T))
  map_add' x y := Subtype.ext (map_add (comparisonMapRing T) ⟨x, subalgebra_le T x.2⟩ ⟨y, subalgebra_le T y.2⟩)

lemma coe_inclusion_subalgebra (y : seriesAlgebra T) : (algebraToRing T hTay y : bounded (Fin n ⊕ Fin n') P) = comparisonMapRing T ⟨y, subalgebra_le T y.2⟩ := rfl

end

def extendedIdeal (hBig : LargeAction k P) : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FieldExtensionData k P where
  Q := P
  big := hBig
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma subst_map_substSeries {τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P}
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (g : P →+* P) {σ : Fin j → series j P}
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hst : ∀ i, subst τ (map g (T.st i)) = subst T.st (σ i)) (c : series j P) :
    subst τ (map g (subst T.st c)) = subst T.st (subst σ (map g c)) := by
  have hs := hasSubst_substSeries T
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hsσ : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hsg : HasSubst (fun i => map g (T.st i)) := hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, substSeries_C, map_zero]
  rw [map_subst hs, subst_comp_subst_apply hsg hsτ, subst_comp_subst_apply hsσ hs]
  simp only [hst]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra
