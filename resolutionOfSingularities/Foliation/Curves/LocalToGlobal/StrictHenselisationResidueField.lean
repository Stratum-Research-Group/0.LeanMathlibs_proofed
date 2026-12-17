import Foliation.Curves.LocalToGlobal.StrictHenselisationIndEtale
import Foliation.Curves.Local.Uniformization.SubalgebraInterField
import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E} [CharZero k]

section NFsRes

variable {hac : IsAlgClosed E} {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {S : Subalgebra k E} {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S}

instance StrictHenselisationInClosure.instIsLocalRingStrictHenselisation : IsLocalRing (strictHenselizationAlongValuation hac htriv S hS hSn) := isLocalRing_strictHenselizationAlongValuation

theorem StrictHenselisationInClosure.mem_strictHenselizationAlongValuation_of_simple_root (F : E[X]) (hF : F.Monic) (hc : ∀ i, F.coeff i ∈ strictHenselizationAlongValuation hac htriv S hS hSn) {y : E}
    (hy : F.IsRoot y) (hd : V.valuation (F.derivative.eval y) = 1) : y ∈ strictHenselizationAlongValuation hac htriv S hS hSn := by
  classical
  obtain ⟨η1, hη1, hcη⟩ := exists_common_henselRoot (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn)
    ((Finset.range (F.natDegree + 1)).image F.coeff) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hc i)
  have hcoef : ∀ i, F.coeff i ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1 := by
    intro i
    rcases le_or_gt i F.natDegree with h | h
    · exact hcη _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le h), rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _
  obtain ⟨η, hη, hyη, -⟩ := mem_localizedAdjoin_of_simple_root hac htriv hS hSn hη1 F hF hcoef hy hd
  exact ⟨η, hη, hyη⟩

theorem StrictHenselisationInClosure.coe_eval_strictHenselizationAlongValuation (p : Polynomial (strictHenselizationAlongValuation hac htriv S hS hSn)) (x : strictHenselizationAlongValuation hac htriv S hS hSn) :
    ((p.eval x : strictHenselizationAlongValuation hac htriv S hS hSn) : E) = (p.map (strictHenselizationAlongValuation hac htriv S hS hSn).val.toRingHom).eval (x : E) := by
  rw [eval_map, show (x : E) = (strictHenselizationAlongValuation hac htriv S hS hSn).val.toRingHom x from rfl, eval₂_at_apply]; rfl

theorem StrictHenselisationInClosure.isAlgClosed_residueField_strictHenselizationAlongValuation : IsAlgClosed (ResidueField (strictHenselizationAlongValuation hac htriv S hS hSn)) := by
  classical
  haveI := hac
  set H := strictHenselizationAlongValuation hac htriv S hS hSn with hHdef
  have hCZ : CharZero (ResidueField H) :=
    (RingHom.charZero_iff ((residue H).comp (algebraMap k H)).injective).1 inferInstance
  refine IsAlgClosed.of_exists_root _ fun p hpm hpi => ?_
  have hsep : p.Separable := PerfectField.separable_of_irreducible hpi
  obtain ⟨a, b, hab⟩ := hsep
  have hlift : ∀ q : Polynomial (ResidueField H), q ∈ lifts (residue H) := fun q =>
    (lifts_iff_coeff_lifts q).2 fun n => residue_surjective (q.coeff n)
  obtain ⟨F0, hF0, hF0deg, hF0m⟩ := lifts_and_natDegree_eq_and_monic (hlift p) hpm
  obtain ⟨A, hA⟩ := hlift a
  obtain ⟨B, hB⟩ := hlift b
  have hA' : A.map (residue H) = a := hA
  have hB' : B.map (residue H) = b := hB
  set F := F0.map H.val.toRingHom with hFdef
  have hFm : F.Monic := hF0m.map _
  have hFc : ∀ i, F.coeff i ∈ H := fun i => by rw [hFdef, coeff_map]; exact (F0.coeff i).2
  have hdeg : F.degree ≠ 0 := by
    rw [hFdef, degree_map_eq_of_injective (f := H.val.toRingHom) (fun a b h => Subtype.ext h) F0,
      degree_eq_natDegree hF0m.ne_zero, hF0deg]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hpi)
    exact_mod_cast this.ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root F hdeg
  have hyV : y ∈ V := Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V F hFm (fun i => mem_valuationSubring_of_mem_strictHenselizationAlongValuation (hFc i)) hy

  set D : Polynomial H := A * F0 + B * derivative F0 - 1 with hD
  have hDmap : D.map (residue H) = 0 := by
    rw [hD]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, ← derivative_map,
      hA', hB', hF0, hab, sub_self]
  have hDc : ∀ i, V.valuation ((D.coeff i : H) : E) < 1 := by
    intro i
    have h0 : residue H (D.coeff i) = 0 := by rw [← coeff_map, hDmap, coeff_zero]
    rw [residue_eq_zero_iff] at h0
    exact (mem_maximalIdeal_strictHenselizationAlongValuation _).1 h0
  have hDy : V.valuation ((D.map H.val.toRingHom).eval y) < 1 := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [_root_.map_mul, _root_.map_pow, coeff_map]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 hyV) i)) (hDc i)
  have e : (D.map H.val.toRingHom).eval y =
      (A.map H.val.toRingHom).eval y * F.eval y + (B.map H.val.toRingHom).eval y * F.derivative.eval y - 1 := by
    rw [hD, hFdef]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_sub, eval_add,
      eval_mul, eval_one, derivative_map]
  rw [hy.eq_zero, mul_zero, zero_add] at e
  have hBF : V.valuation ((B.map H.val.toRingHom).eval y * F.derivative.eval y) = 1 := by
    have e2 : (B.map H.val.toRingHom).eval y * F.derivative.eval y = 1 + (D.map H.val.toRingHom).eval y := by
      rw [e]; ring
    rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [_root_.map_one]; exact hDy), _root_.map_one]
  have hBc : ∀ i, (B.map H.val.toRingHom).coeff i ∈ V := fun i => by rw [coeff_map]; exact mem_valuationSubring_of_mem_strictHenselizationAlongValuation (B.coeff i).2
  have hFdc : ∀ i, F.derivative.coeff i ∈ V := fun i => by
    rw [coeff_derivative]; exact mul_mem (mem_valuationSubring_of_mem_strictHenselizationAlongValuation (hFc _)) (by exact_mod_cast natCast_mem V (i + 1))
  have hd : V.valuation (F.derivative.eval y) = 1 := by
    rw [_root_.map_mul, mul_comm] at hBF
    exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V (Foliation.Curves.LocalToGlobal.valuation_eval_le_one V _ (fun i => (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hFdc i)) ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 hyV))
      (Foliation.Curves.LocalToGlobal.valuation_eval_le_one V _ (fun i => (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hBc i)) ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 hyV)) hBF
  have hyH : y ∈ H := mem_strictHenselizationAlongValuation_of_simple_root F hFm hFc hy hd
  refine ⟨residue H ⟨y, hyH⟩, ?_⟩
  rw [← hF0, eval_map, eval₂_at_apply]
  have : F0.eval ⟨y, hyH⟩ = 0 := by
    apply Subtype.ext
    rw [coe_eval_strictHenselizationAlongValuation, ← hFdef]; exact hy
  rw [this, _root_.map_zero]

end NFsRes

end Foliation.Curves.LocalToGlobal
