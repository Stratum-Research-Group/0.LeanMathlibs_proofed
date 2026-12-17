import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses

universe u

open Polynomial

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

noncomputable def evAlgHom_of_isStdRg (hS : S.IsStandardRings) : S.strictHenselization →ₐ[k] Ω where
  toFun h := S.residueEval h
  map_one' := by simpa using hS.residueEval_algebraMap 1
  map_mul' a b := hS.residueEval_mul a a.2 b b.2
  map_zero' := by simpa using hS.residueEval_algebraMap 0
  map_add' a b := hS.residueEval_add a a.2 b b.2
  commutes' c := hS.residueEval_algebraMap c

@[simp] theorem evAlgHom_apply_of_isStdRg (hS : S.IsStandardRings) (h : S.strictHenselization) : evAlgHom_of_isStdRg hS h = S.residueEval h := rfl

noncomputable def resAlgHom_of_isStdRg (hS : S.IsStandardRings) : S.localRing →ₐ[k] Ω where
  toFun h := S.residueMap h
  map_one' := by simpa using hS.residueMap_algebraMap 1
  map_mul' a b := hS.residueMap_mul a a.2 b b.2
  map_zero' := by simpa using hS.residueMap_algebraMap 0
  map_add' a b := hS.residueMap_add a a.2 b b.2
  commutes' c := hS.residueMap_algebraMap c

@[simp] theorem resAlgHom_apply_of_isStdRg (hS : S.IsStandardRings) (h : S.localRing) : resAlgHom_of_isStdRg hS h = S.residueMap h := rfl

theorem o_subset_K_of_isStdRg (hS : S.IsStandardRings) : (S.localRing : Set E) ⊆ S.functionField := by
  intro h hh
  rw [hS.localRing_eq] at hh
  obtain ⟨a, b, -, rfl⟩ := hh
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem o_le_oSharp_of_isStdRg (hS : S.IsStandardRings) : S.localRing ≤ S.kummerNormalization := by
  intro h hh
  have : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨?_, ?_⟩
    · exact IntermediateField.algebraMap_mem _ (⟨h, o_subset_K_of_isStdRg hS hh⟩ : S.functionField)
    · exact isIntegral_algebraMap (R := S.localRing) (x := (⟨h, hh⟩ : S.localRing))
  exact this

theorem o_le_strictHensel_of_isStdRg (hS : S.IsStandardRings) : S.localRing ≤ S.strictHenselization := (o_le_oSharp_of_isStdRg hS).trans hS.kummerNormalization_le

theorem residueCoordLift_mem_O_of_isStdRg (hS : S.IsStandardRings) (p : S.CoordIndex) : S.residueCoordLift p ∈ S.localRing := by
  obtain ⟨a, b, -, hb, he⟩ := hS.residueCoordLift_fraction p
  have : S.residueCoordLift p ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact ⟨a, b, hb, he⟩
  exact this

def liftedCoordinates_of_isStdRg (hS : S.IsStandardRings) (p : S.CoordIndex) : S.localRing := ⟨S.residueCoordLift p, residueCoordLift_mem_O_of_isStdRg hS p⟩

theorem res_aeval_liftedCoordinates_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial S.CoordIndex k) :
    resAlgHom_of_isStdRg hS (MvPolynomial.aeval (liftedCoordinates_of_isStdRg hS) P) = MvPolynomial.aeval S.residueCoord P := by
  have : (resAlgHom_of_isStdRg hS).comp (MvPolynomial.aeval (liftedCoordinates_of_isStdRg hS)) = MvPolynomial.aeval S.residueCoord := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, resAlgHom_apply_of_isStdRg]
    exact hS.residueMap_residueCoordLift i
  exact DFunLike.congr_fun this P

theorem coe_aeval_liftedCoordinates_of_isStdRg (hS : S.IsStandardRings) (P : MvPolynomial S.CoordIndex k) :
    ((MvPolynomial.aeval (liftedCoordinates_of_isStdRg hS) P : S.localRing) : E) = MvPolynomial.aeval S.residueCoordLift P := by
  have : S.localRing.val.comp (MvPolynomial.aeval (liftedCoordinates_of_isStdRg hS)) = MvPolynomial.aeval S.residueCoordLift := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [liftedCoordinates_of_isStdRg]
  exact DFunLike.congr_fun this P

theorem inv_mem_O_of_res_ne_zero_of_isStdRg (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.localRing) (hr : S.residueMap h ≠ 0) : h⁻¹ ∈ S.localRing := by
  by_contra hc
  exact hr ((hS.residueMap_eq_zero_iff h hh).2 (Or.inr hc))

theorem ft_subset_O_of_isStdRg (hS : S.IsStandardRings) : (S.liftField : Set E) ⊆ S.localRing := by
  intro x hx
  have hx' : x ∈ IntermediateField.adjoin k (Set.range S.residueCoordLift) := hx
  rw [IntermediateField.mem_adjoin_iff_div] at hx'
  obtain ⟨r, hr, s, hs, rfl⟩ := hx'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  change MvPolynomial.aeval S.residueCoordLift P / MvPolynomial.aeval S.residueCoordLift Q ∈ S.localRing
  by_cases hQ : MvPolynomial.aeval S.residueCoordLift Q = 0
  · rw [hQ, div_zero]; exact S.localRing.zero_mem
  · have hQ0 : Q ≠ 0 := by rintro rfl; exact hQ (_root_.map_zero _)
    have hP : MvPolynomial.aeval S.residueCoordLift P ∈ S.localRing := by
      rw [← coe_aeval_liftedCoordinates_of_isStdRg hS]; exact Subtype.property _
    have hQm : MvPolynomial.aeval S.residueCoordLift Q ∈ S.localRing := by
      rw [← coe_aeval_liftedCoordinates_of_isStdRg hS]; exact Subtype.property _
    have hres : S.residueMap (MvPolynomial.aeval S.residueCoordLift Q) ≠ 0 := by
      rw [← coe_aeval_liftedCoordinates_of_isStdRg hS, ← resAlgHom_apply_of_isStdRg hS, res_aeval_liftedCoordinates_of_isStdRg hS]
      intro h0
      exact hQ0 ((algebraicIndependent_residueCoord_of_isStdRg hS) (h0.trans (_root_.map_zero _).symm))
    rw [div_eq_mul_inv]
    exact S.localRing.mul_mem hP (inv_mem_O_of_res_ne_zero_of_isStdRg hS hQm hres)

theorem ft_subset_strictHensel_of_isStdRg (hS : S.IsStandardRings) : (S.liftField : Set E) ⊆ S.strictHenselization := fun _ h => o_le_strictHensel_of_isStdRg hS (ft_subset_O_of_isStdRg hS h)

theorem ev_eq_res_of_mem_liftField_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.liftField) : S.residueEval a = S.residueMap a :=
  hS.residueEval_eq_residueMap a (ft_subset_O_of_isStdRg hS ha)

noncomputable def resFTAlgHom_of_isStdRg (hS : S.IsStandardRings) : S.liftField →ₐ[k] Ω :=
  (resAlgHom_of_isStdRg hS).comp
    { toFun := fun a => (⟨a, ft_subset_O_of_isStdRg hS a.2⟩ : S.localRing)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

@[simp] theorem resFTAlgHom_apply_of_isStdRg (hS : S.IsStandardRings) (a : S.liftField) : resFTAlgHom_of_isStdRg hS a = S.residueMap a := rfl

theorem res_injOn_liftField_of_isStdRg (hS : S.IsStandardRings) : ∀ a ∈ S.liftField, ∀ b ∈ S.liftField, S.residueMap a = S.residueMap b → a = b := by
  intro a ha b hb h
  have := (resFTAlgHom_of_isStdRg hS : S.liftField →+* Ω).injective (show resFTAlgHom_of_isStdRg hS ⟨a, ha⟩ = resFTAlgHom_of_isStdRg hS ⟨b, hb⟩ from h)
  exact congrArg Subtype.val this

end StrictHenselianSetting

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem isAlgebraic_residueField_over_res_liftField_of_isStdRg (hS : S.IsStandardRings) :
    ∀ a ∈ S.residueField, IsAlgebraic (IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E))) a := by
  intro a ha
  have h2 := ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg hS (le_relAlgClosure _ ha)
  rw [mem_relAlgClosure_iff] at h2
  have hle : IntermediateField.adjoin k (Set.range S.residueCoord) ≤
      IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E)) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨S.residueCoordLift p, ?_, hS.residueMap_residueCoordLift p⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  let _ : Algebra (IntermediateField.adjoin k (Set.range S.residueCoord))
      (IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E))) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin k (Set.range S.residueCoord))
      (IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E))) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h2.tower_top.isAlgebraic

theorem aeval_mem_of_liftField_subset' {H : Subalgebra k E} (hH : (S.liftField : Set E) ⊆ H) {x : E} (hx : x ∈ H)
    (q : Polynomial S.liftField) : aeval x q ∈ H := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact H.mul_mem (hH (q.coeff i).2) (H.pow_mem hx i)

theorem inv_mem_strictHensel_of_isStdRg (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.strictHenselization) (h0 : S.residueEval h ≠ 0) : h⁻¹ ∈ S.strictHenselization := by
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  have hnm : (⟨h, hh⟩ : S.strictHenselization) ∉ IsLocalRing.maximalIdeal S.strictHenselization := fun hm => h0 ((hmax _).1 hm)
  have hu : IsUnit (⟨h, hh⟩ : S.strictHenselization) := by
    by_contra hc
    exact hnm ((IsLocalRing.mem_maximalIdeal _).2 hc)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : h * (v : E) = 1 := congrArg Subtype.val hv
  rw [inv_eq_of_mul_eq_one_right hv']
  exact v.2

theorem ev_ne_zero_of_mem_liftFieldAlgClosure_of_isStdRg (hS : S.IsStandardRings) {h : E} (hh : h ∈ S.liftFieldAlgClosure) (h0 : h ≠ 0) : S.residueEval h ≠ 0 := by
  intro hev
  have hint : IsIntegral S.liftField h := hh.2.isIntegral
  have hc0 : (minpoly S.liftField h).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  have hp0 : aeval h (minpoly S.liftField h) = 0 := minpoly.aeval _ _
  have key : aeval h (minpoly S.liftField h).divX * h + (((minpoly S.liftField h).coeff 0 : S.liftField) : E) = 0 := by
    have := congrArg (aeval h) (divX_mul_X_add (minpoly S.liftField h))
    rw [hp0] at this
    simpa [_root_.map_add, _root_.map_mul, aeval_X, aeval_C] using this
  have hg : aeval h (minpoly S.liftField h).divX ∈ S.strictHenselization := aeval_mem_of_liftField_subset' (ft_subset_strictHensel_of_isStdRg hS) hh.1 _
  have hc : (((minpoly S.liftField h).coeff 0 : S.liftField) : E) ∈ S.strictHenselization := ft_subset_strictHensel_of_isStdRg hS ((minpoly S.liftField h).coeff 0).2
  have e0 : S.residueEval (0 : E) = 0 := by simpa using hS.residueEval_algebraMap 0
  have e1 : S.residueEval (1 : E) = 1 := by simpa using hS.residueEval_algebraMap 1
  have hev0 : S.residueEval (((minpoly S.liftField h).coeff 0 : S.liftField) : E) = 0 := by
    have h1 := hS.residueEval_add _ (S.strictHenselization.mul_mem hg hh.1) _ hc
    rw [hS.residueEval_mul _ hg _ hh.1, key, e0, hev, mul_zero, zero_add] at h1
    exact h1.symm
  have hcne : (((minpoly S.liftField h).coeff 0 : S.liftField) : E) ≠ 0 := fun h' => hc0 (Subtype.ext h')
  have hci : (((minpoly S.liftField h).coeff 0 : S.liftField) : E)⁻¹ ∈ S.strictHenselization :=
    ft_subset_strictHensel_of_isStdRg hS (S.liftField.inv_mem ((minpoly S.liftField h).coeff 0).2)
  have h2 := hS.residueEval_mul _ hc _ hci
  rw [mul_inv_cancel₀ hcne, e1, hev0, zero_mul] at h2
  exact one_ne_zero h2

noncomputable def FTaField_of_isStdRg (hS : S.IsStandardRings) : IntermediateField k E where
  carrier := S.liftFieldAlgClosure
  mul_mem' ha hb := ⟨S.strictHenselization.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
  add_mem' ha hb := ⟨S.strictHenselization.add_mem ha.1 hb.1, ha.2.add hb.2⟩
  algebraMap_mem' c := ⟨S.strictHenselization.algebraMap_mem c, by
    rw [IsScalarTower.algebraMap_apply k S.liftField E c]; exact isAlgebraic_algebraMap _⟩
  inv_mem' x hx := by
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact ⟨S.strictHenselization.zero_mem, isAlgebraic_zero⟩
    · exact ⟨inv_mem_strictHensel_of_isStdRg hS hx.1 (ev_ne_zero_of_mem_liftFieldAlgClosure_of_isStdRg hS hx h0), hx.2.inv⟩

theorem coe_FTaField_of_isStdRg (hS : S.IsStandardRings) : ((FTaField_of_isStdRg hS : IntermediateField k E) : Set E) = S.liftFieldAlgClosure := rfl

theorem ev_sub_of_isStdRg (hS : S.IsStandardRings) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) :
    S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  have := _root_.map_sub (evAlgHom_of_isStdRg hS) ⟨a, ha⟩ ⟨b, hb⟩
  simpa using this

theorem ev_injOn_liftFieldAlgClosure_of_isStdRg (hS : S.IsStandardRings) : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b := by
  intro a ha b hb h
  by_contra hne
  have hab : a - b ∈ S.liftFieldAlgClosure := (FTaField_of_isStdRg hS).sub_mem ha hb
  exact ev_ne_zero_of_mem_liftFieldAlgClosure_of_isStdRg hS hab (sub_ne_zero.2 hne) (by rw [ev_sub_of_isStdRg hS ha.1 hb.1, h, sub_self])

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
