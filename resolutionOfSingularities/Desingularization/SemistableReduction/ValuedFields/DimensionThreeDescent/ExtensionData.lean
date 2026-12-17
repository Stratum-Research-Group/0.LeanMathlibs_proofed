import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.UnitBallRoots
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem map_sub_mem_cohomology (H : Subfield K) (P : H[X]) : MemInverseSet H (P.map H.subtype) := map_mem H P

theorem eval_map_sub (H : Subfield K) (P : H[X]) (x : K) : (P.map H.subtype).eval x = aeval x P := by
  rw [eval_map, aeval_def]; rfl

structure ExtensionData (HH : Subfield K) (θ θ' : K) (μH : HH[X]) (E : HH ≃+* HH) : Prop where
  int : IsIntegral (residueSet HH) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)
  mon : μH.Monic
  deg : μH.natDegree = (minpoly (residueSet HH) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).natDegree
  root : aeval θ μH = 0
  root' : aeval θ' (μH.map E.toRingHom) = 0
  le1 : ‖θ‖ ≤ 1
  le1' : ‖θ'‖ ≤ 1
  res' : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ' = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ
  iso : ∀ x, ‖(E x : K)‖ = ‖(x : K)‖
  mem' : θ' ∈ HH ⊔ Subfield.closure {θ}
  mem : θ ∈ HH ⊔ Subfield.closure {θ'}

variable {HH : Subfield K} {θ θ' : K} {μH : HH[X]} {E : HH ≃+* HH}

theorem ExtensionData.norm_le_one (X : ExtensionData HH θ θ' μH E) {P : HH[X]} (hP : P.degree < μH.natDegree) (i : ℕ) :
    ‖(P.coeff i : K)‖ ≤ ‖aeval θ P‖ := by
  have := isOrthogonal HH X.int X.le1 rfl (F := P.map HH.subtype) (map_sub_mem_cohomology HH P)
    (by rw [degree_map, ← X.deg]; exact hP) i
  rwa [coeff_map, eval_map_sub] at this

theorem ExtensionData.norm_sub_le (X : ExtensionData HH θ θ' μH E) {P : HH[X]} (hP : P.degree < μH.natDegree) (i : ℕ) :
    ‖(P.coeff i : K)‖ ≤ ‖aeval θ' P‖ := by
  have := isOrthogonal HH X.int X.le1' X.res' (F := P.map HH.subtype) (map_sub_mem_cohomology HH P)
    (by rw [degree_map, ← X.deg]; exact hP) i
  rwa [coeff_map, eval_map_sub] at this

theorem ExtensionData.eq_of_aeval_eq (X : ExtensionData HH θ θ' μH E) {P : HH[X]} (h : aeval θ P = 0) : μH ∣ P := by
  rw [← modByMonic_eq_zero_iff_dvd X.mon]
  have hd : (P %ₘ μH).degree < μH.natDegree := by
    rw [← degree_eq_natDegree X.mon.ne_zero]; exact degree_modByMonic_lt _ X.mon
  have h0 : aeval θ (P %ₘ μH) = 0 := by
    have e := modByMonic_add_div P μH
    rw [← e, map_add, map_mul, X.root, zero_mul, add_zero] at h
    exact h
  ext i
  have := X.norm_le_one hd i
  rw [h0, norm_zero] at this
  rw [coeff_zero]; have h := norm_le_zero_iff.1 this; exact_mod_cast h

noncomputable def ExtensionData.fieldHom (_ : ExtensionData HH θ θ' μH E) : HH[X] →+* K :=
  (Polynomial.aeval θ').toRingHom.comp (Polynomial.mapRingHom E.toRingHom)

theorem ExtensionData.lift_apply (X : ExtensionData HH θ θ' μH E) (P : HH[X]) :
    X.fieldHom P = aeval θ' (P.map E.toRingHom) := rfl

theorem ExtensionData.lift_congr (X : ExtensionData HH θ θ' μH E) {P Q : HH[X]} (h : aeval θ P = aeval θ Q) :
    X.fieldHom P = X.fieldHom Q := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  obtain ⟨T, hT⟩ := X.eq_of_aeval_eq h
  rw [hT, map_mul, X.lift_apply μH, X.root', zero_mul]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
