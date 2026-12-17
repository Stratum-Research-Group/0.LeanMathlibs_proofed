import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralSeriesReduction
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)

noncomputable def taylorOverExtension : T.KK →+* MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
  (MvPowerSeries.map (E.i : P →+* E.Q)).comp T.taylor

lemma norm_coeff_taylorOverExtension_le (x : T.KK) (I : Fin n ⊕ Fin n' →₀ ℕ) : ‖coeff I (taylorOverExtension T E x)‖ ≤ ‖(x : P)‖ := by
  simp only [taylorOverExtension, RingHom.comp_apply, coeff_map]
  rw [show ‖(E.i : P →+* E.Q) (coeff I (T.taylor x))‖ = ‖coeff I (T.taylor x)‖ from E.iso _]
  exact T.norm_coeff_taylor_le x I

lemma constantCoeff_taylorOverExtension (x : T.KK) : constantCoeff (taylorOverExtension T E x) = E.i x := by
  simp only [taylorOverExtension, RingHom.comp_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, T.constantCoeff_taylor]
  rfl

lemma supNorm_taylorOverExtension (x : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (taylorOverExtension T E x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorOverExtension_le T E x))
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, norm_coeff_taylorOverExtension_le T E x⟩ (0 : Fin n ⊕ Fin n' →₀ ℕ)
  rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorOverExtension, show ‖E.i (x : P)‖ = ‖(x : P)‖ from E.iso _]
    at this

lemma isIntegralSeries_taylorOverExtension {x : T.KK} (h : ‖(x : P)‖ ≤ 1) : IsIntegralSeries (taylorOverExtension T E x) := fun I =>
  (norm_coeff_taylorOverExtension_le T E x I).trans h

variable [LinearOrder (Fin n ⊕ Fin n')]

noncomputable def residue (x : T.KK) : ResidueFractionField (Fin n ⊕ Fin n') E.Q :=
  if h : ‖(x : P)‖ ≤ 1 then reduction _ _ ⟨taylorOverExtension T E x, isIntegralSeries_taylorOverExtension T E h⟩ else 0

lemma residue_eq_reduction {x : T.KK} (h : ‖(x : P)‖ ≤ 1) : residue T E x = reduction _ _ ⟨taylorOverExtension T E x, isIntegralSeries_taylorOverExtension T E h⟩ :=
  dif_pos h

lemma norm_add_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma norm_mul_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

lemma residue_add {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) :
    residue T E (x + y) = residue T E x + residue T E y := by
  rw [residue_eq_reduction T E hx, residue_eq_reduction T E hy, residue_eq_reduction T E (norm_add_le_one hx hy), ← map_add]
  congr 1; exact Subtype.ext (map_add _ _ _)

lemma residue_mul {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) :
    residue T E (x * y) = residue T E x * residue T E y := by
  rw [residue_eq_reduction T E hx, residue_eq_reduction T E hy, residue_eq_reduction T E (norm_mul_le_one hx hy), ← map_mul]
  congr 1; exact Subtype.ext (map_mul _ _ _)

lemma residue_neg {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : residue T E (-x) = -residue T E x := by
  rw [residue_eq_reduction T E hx, residue_eq_reduction T E (by rw [Subfield.coe_neg, norm_neg]; exact hx), ← map_neg]
  congr 1; exact Subtype.ext (map_neg _ _)

lemma residue_one : residue T E 1 = 1 := by
  rw [residue_eq_reduction T E (by simp), ← map_one (reduction _ _)]
  congr 1; exact Subtype.ext (map_one _)

lemma residue_zero : residue T E 0 = 0 := by
  rw [residue_eq_reduction T E (by simp), ← map_zero (reduction _ _)]
  congr 1; exact Subtype.ext (map_zero _)

lemma residue_eq_zero_iff {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : residue T E x = 0 ↔ ‖(x : P)‖ < 1 := by
  rw [residue_eq_reduction T E hx, reduction_eq_zero_iff]; show Desingularization.NonarchimedeanAnalysis.supNorm (taylorOverExtension T E x) < 1 ↔ _; rw [supNorm_taylorOverExtension]

lemma residue_eq_of_norm_sub_lt_one {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1)
    (hxy : ‖(x : P) - y‖ < 1) : residue T E x = residue T E y := by
  have hny : ‖((-y : T.KK) : P)‖ ≤ 1 := by rw [Subfield.coe_neg, norm_neg]; exact hy
  have h0 : residue T E (x + -y) = 0 := by
    rw [residue_eq_zero_iff T E (norm_add_le_one hx hny)]
    rw [Subfield.coe_add, Subfield.coe_neg, ← sub_eq_add_neg]; exact hxy
  rw [residue_add T E hx hny, residue_neg T E hy] at h0
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h0)

noncomputable def residueSubfield (L : Subfield P) (hL : L ≤ T.KK) : Subfield (ResidueFractionField (Fin n ⊕ Fin n') E.Q) where
  carrier := {ω | ∃ x : T.KK, (x : P) ∈ L ∧ ‖(x : P)‖ ≤ 1 ∧ residue T E x = ω}
  mul_mem' := by
    rintro _ _ ⟨x, hxL, hx, rfl⟩ ⟨y, hyL, hy, rfl⟩
    exact ⟨x * y, L.mul_mem hxL hyL, norm_mul_le_one hx hy, residue_mul T E hx hy⟩
  one_mem' := ⟨1, L.one_mem, by simp, residue_one T E⟩
  add_mem' := by
    rintro _ _ ⟨x, hxL, hx, rfl⟩ ⟨y, hyL, hy, rfl⟩
    exact ⟨x + y, L.add_mem hxL hyL, norm_add_le_one hx hy, residue_add T E hx hy⟩
  zero_mem' := ⟨0, L.zero_mem, by simp, residue_zero T E⟩
  neg_mem' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact ⟨-x, L.neg_mem hxL, by rw [Subfield.coe_neg, norm_neg]; exact hx, residue_neg T E hx⟩
  inv_mem' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    by_cases h1 : ‖(x : P)‖ < 1
    · rw [(residue_eq_zero_iff T E hx).2 h1, _root_.inv_zero]; exact ⟨0, L.zero_mem, by simp, residue_zero T E⟩
    · have hx1 : ‖(x : P)‖ = 1 := le_antisymm hx (not_lt.1 h1)
      have hx0 : (x : P) ≠ 0 := by intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
      have hxi : ‖((x⁻¹ : T.KK) : P)‖ ≤ 1 := by rw [Subfield.coe_inv, norm_inv, hx1, inv_one]
      refine ⟨x⁻¹, by rw [Subfield.coe_inv]; exact L.inv_mem hxL, hxi, ?_⟩
      have hm : residue T E x * residue T E x⁻¹ = 1 := by
        rw [← residue_mul T E hx hxi, mul_inv_cancel₀ (fun h => hx0 (by rw [h]; rfl)), residue_one]
      exact (eq_inv_of_mul_eq_one_right hm)

lemma residue_mem_residueSubfield {L : Subfield P} (hL : L ≤ T.KK) {x : T.KK} (hxL : (x : P) ∈ L)
    (hx : ‖(x : P)‖ ≤ 1) : residue T E x ∈ residueSubfield T E L hL := ⟨x, hxL, hx, rfl⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)

noncomputable def extendedSubstSeries (i : Fin j) : MvPowerSeries (Fin n ⊕ Fin n') E.Q :=
  MvPowerSeries.map (E.i : P →+* E.Q) (T.st i)

lemma extendedSubstSeries_eq (i : Fin j) :
    extendedSubstSeries T E i = taylorOverExtension T E ⟨T.u i, T.le₂ (T.u i).2⟩ - C (E.i ((T.u i : T.K') : P)) := by
  simp only [extendedSubstSeries, T.st_eq, map_sub, map_C, taylorOverExtension, RingHom.comp_apply]; rfl

lemma constantCoeff_baseSeries (i : Fin j) : constantCoeff (T.st i) = 0 := by
  rw [T.st_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma constantCoeff_extendedSubstSeries (i : Fin j) : constantCoeff (extendedSubstSeries T E i) = 0 := by
  rw [extendedSubstSeries_eq, map_sub, constantCoeff_taylorOverExtension, constantCoeff_C, sub_self]

lemma isIntegralSeries_extendedSubstSeries (hp : 0 < p) (i : Fin j) : IsIntegralSeries (extendedSubstSeries T E i) := fun I => by
  rw [extendedSubstSeries_eq, map_sub, coeff_C]
  split_ifs with h
  · rw [h, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorOverExtension, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]
    exact (norm_coeff_taylorOverExtension_le T E _ I).trans ((T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i)

lemma isIntegralSeries_subst_extendedSubstSeries (hp : 0 < p) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q} (hf : IsIntegralSeries f) : IsIntegralSeries (subst (extendedSubstSeries T E) f) :=
  norm_coeff_subst_le _ (constantCoeff_extendedSubstSeries T E) (isIntegralSeries_extendedSubstSeries T E hp) zero_le_one hf

variable [LinearOrder (Fin n ⊕ Fin n')]

noncomputable def substResidueSubring (hp : 0 < p) : Subring (ResidueFractionField (Fin n ⊕ Fin n') E.Q) where
  carrier := {ω | ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, ∃ hf : IsIntegralSeries f, reduction _ _ ⟨subst (extendedSubstSeries T E) f, isIntegralSeries_subst_extendedSubstSeries T E hp hf⟩ = ω}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f * g, isIntegralSeries_mul hf hg, ?_⟩
    rw [← map_mul]; congr 1
    exact Subtype.ext (subst_mul (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)) f g)
  one_mem' := by
    refine ⟨1, isIntegralSeries_one, ?_⟩
    rw [← map_one (reduction _ _)]; congr 1
    apply Subtype.ext
    show subst (extendedSubstSeries T E) 1 = 1
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)), map_one]
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, isIntegralSeries_add hf hg, ?_⟩
    rw [← map_add]; congr 1
    exact Subtype.ext (subst_add (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)) f g)
  zero_mem' := by
    refine ⟨0, fun I => by simp, ?_⟩
    rw [← map_zero (reduction _ _)]; congr 1
    apply Subtype.ext
    show subst (extendedSubstSeries T E) 0 = 0
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)), map_zero]
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨-f, fun I => by rw [map_neg, norm_neg]; exact hf I, ?_⟩
    rw [← map_neg]; congr 1
    apply Subtype.ext
    show subst (extendedSubstSeries T E) (-f) = -subst (extendedSubstSeries T E) f
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)), map_neg]

noncomputable def substResidueClosure (hp : 0 < p) : Subfield (ResidueFractionField (Fin n ⊕ Fin n') E.Q) :=
  Subfield.closure (substResidueSubring T E hp : Set (ResidueFractionField (Fin n ⊕ Fin n') E.Q))

lemma residue_mem_substResidueClosure (hp : 0 < p) (hTaylorFactors : TaylorFactorsThroughSubst k p) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {x : T.KK}
    (hxK : (x : P) ∈ T.K') (hx : ‖(x : P)‖ ≤ 1) : residue T E x ∈ substResidueClosure T E hp := by
  obtain ⟨tay', -, -, hle, heq⟩ := hTaylorFactors K P η n n' j T hbig
  set x' : T.K' := ⟨x, hxK⟩
  have hxx : x = ⟨(x' : P), T.le₂ x'.2⟩ := rfl
  set f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := MvPowerSeries.map (E.i : P →+* E.Q) (tay' x')
  have hf : IsIntegralSeries f := fun I => by
    simp only [f, coeff_map]
    rw [show ‖(E.i : P →+* E.Q) (coeff I (tay' x'))‖ = ‖coeff I (tay' x')‖ from E.iso _]
    exact (hle x' I).trans hx
  have e : taylorOverExtension T E x = subst (extendedSubstSeries T E) f := by
    simp only [taylorOverExtension, RingHom.comp_apply]
    rw [hxx, heq x', map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_baseSeries T))]
    rfl
  apply Subfield.subset_closure
  refine ⟨f, hf, ?_⟩
  rw [residue_eq_reduction T E hx]; congr 1; exact Subtype.ext e.symm

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
