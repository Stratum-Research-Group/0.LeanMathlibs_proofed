import Foliation.AllRanks.Local.LieAlgebroid.CyclicBlockReduction
import Foliation.AllRanks.Local.TerminalCase.SettingCompatibility

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Splitting TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem memMaxSqAddBoundary_mul_of_isInMaximalIdeal' (hV : D.IsValidWithoutGoodOrDensity n ρ) {h z : E} (hh : IsInMaximalIdeal D.boundaryNormalization h) (hz : IsInMaximalIdeal D.boundaryNormalization z) :
    MemMaxSqAddBoundary D (h * z) := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  obtain ⟨hhO, hhm⟩ := TerminalCase.isInMaximalIdeal_iff.1 hh
  obtain ⟨hzO, hzm⟩ := TerminalCase.isInMaximalIdeal_iff.1 hz
  have h1 : (⟨h, hhO⟩ : D.boundaryNormalization) ∈ nonunitSpan D := Ideal.subset_span fun hu => (mem_maximalIdeal _).1 hhm hu
  have h2 : (⟨z, hzO⟩ : D.boundaryNormalization) ∈ nonunitSpan D := Ideal.subset_span fun hu => (mem_maximalIdeal _).1 hzm hu
  refine ⟨⟨h, hhO⟩ * ⟨z, hzO⟩, ?_, rfl⟩
  unfold maxSqAddBoundaryIdeal
  exact Ideal.mem_sup_left (by rw [pow_two]; exact Ideal.mul_mem_mul h1 h2)

theorem memMaxSqAddBoundary_sum_mul_of_isInMaximalIdeal (hV : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} [Fintype ι] {h z : ι → E}
    (hh : ∀ l, IsInMaximalIdeal D.boundaryNormalization (h l)) (hz : ∀ l, IsInMaximalIdeal D.boundaryNormalization (z l)) : MemMaxSqAddBoundary D (∑ l, h l * z l) :=
  TerminalCase.memMaxSqAddBoundary_sum _ fun l _ => memMaxSqAddBoundary_mul_of_isInMaximalIdeal' hV (hh l) (hz l)

theorem isInMaximalIdeal_of_sharpResidue_eq_zero (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.boundaryNormalization) (h0 : sharpResidue D z = 0) :
    IsInMaximalIdeal D.boundaryNormalization z := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  exact TerminalCase.isInMaximalIdeal_iff.2 ⟨hz, ((sharpResidue_isResidueMap hV).2.2.2.2.2 ⟨z, hz⟩).1 h0⟩

theorem sharpResidue_add_of_mem_osharp (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : E} (ha : a ∈ D.boundaryNormalization) (hb : b ∈ D.boundaryNormalization) :
    sharpResidue D (a + b) = sharpResidue D a + sharpResidue D b := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  exact (sharpResidue_isResidueMap hV).2.2.1 a ha b hb

theorem sharpResidue_sub_of_mem_osharp (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : E} (ha : a ∈ D.boundaryNormalization) (hb : b ∈ D.boundaryNormalization) :
    sharpResidue D (a - b) = sharpResidue D a - sharpResidue D b := by
  have h := sharpResidue_add_of_mem_osharp hV (D.boundaryNormalization.sub_mem ha hb) hb
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem sharpResidue_mul_of_mem_osharp (hV : D.IsValidWithoutGoodOrDensity n ρ) {a b : E} (ha : a ∈ D.boundaryNormalization) (hb : b ∈ D.boundaryNormalization) :
    sharpResidue D (a * b) = sharpResidue D a * sharpResidue D b := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  exact (sharpResidue_isResidueMap hV).2.2.2.1 a ha b hb

theorem sharpResidue_zero_of_validBase (hV : D.IsValidWithoutGoodOrDensity n ρ) : sharpResidue D (0 : E) = 0 := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  have := (sharpResidue_isResidueMap hV).2.2.2.2.1 0
  simpa using this

theorem sharpResidue_sum_of_mem_osharp (hV : D.IsValidWithoutGoodOrDensity n ρ) {ι : Type*} (s : Finset ι) {f : ι → E} (hf : ∀ i ∈ s, f i ∈ D.boundaryNormalization) :
    sharpResidue D (∑ i ∈ s, f i) = ∑ i ∈ s, sharpResidue D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact sharpResidue_zero_of_validBase hV
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sharpResidue_add_of_mem_osharp hV (hf a (Finset.mem_insert_self a s)) (D.boundaryNormalization.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem derivation_sum_smul_apply_fin {ρ : ℕ} (c : Fin ρ → E) (X : Fin ρ → Derivation k E E) (z : E) :
    (∑ j, c j • X j) z = ∑ j, c j * X j z := derivation_sum_smul_apply _ c X z

theorem derivation_apply_lifted_combination (hV : D.IsValidWithoutGoodOrDensity n ρ) {ch : FrameAndBasisChoice D ρ} {bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength}
    (hbd : bd.IsOfChoice ch) (hP : IsHomogeneousParameterCompletion D ch.complement ch.complementDegree) {g : Fin ρ → Ω} {X : Derivation k E E}
    (hfc : HasResidueCoordinates D ch.basis X g) (htt : IsFoliationLogDerivation D X) (hanc : IsResidueDerivation D X (bd.toAlgebroid.anchor g))
    (wh : Fin ch.complementLength → E) (hwh : ∀ l, wh l ∈ D.boundaryNormalization) :
    ∃ γ : Fin ch.complementLength → E, (∀ l, γ l ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (X (∑ l, wh l * ch.complement l) - ∑ l, γ l * ch.complement l) ∧
      ∀ l, sharpResidue D (γ l) = nablaVec (bd.toAlgebroid.anchor g) (bd.secondNormalModule.connMatrixAt g) (fun l' => sharpResidue D (wh l')) l := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  obtain ⟨c, hcO, hX, hres⟩ := hfc
  choose bb hbbO hbbJ hbbR using hbd.isSecondConnection
  have hnlO : ∀ l, ch.complement l ∈ D.boundaryNormalization := fun l => (hP.mem_maxIdeal l).1
  set βX : Fin ch.complementLength → Fin ch.complementLength → E := fun l l' => ∑ j, c j * bb j l l' with hβX
  have hβO : ∀ l l', βX l l' ∈ D.boundaryNormalization := fun l l' =>
    D.boundaryNormalization.sum_mem fun j _ => D.boundaryNormalization.mul_mem (hcO j) (hbbO j l l')
  have hXnl : ∀ l, MemMaxSqAddBoundary D (X (ch.complement l) - ∑ l', βX l l' * ch.complement l') := by
    intro l
    have e1 : ∑ l', βX l l' * ch.complement l' = ∑ j, c j * ∑ l', bb j l l' * ch.complement l' := by
      simp only [hβX, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have e2 : X (ch.complement l) - ∑ l', βX l l' * ch.complement l' =
        ∑ j, c j * (ch.basis j (ch.complement l) - ∑ l', bb j l l' * ch.complement l') := by
      rw [e1, hX, derivation_sum_smul_apply_fin, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
    rw [e2]
    exact TerminalCase.memMaxSqAddBoundary_sum _ fun j _ => TerminalCase.memMaxSqAddBoundary_mul_left (hcO j) (hbbJ j l)
  set γ : Fin ch.complementLength → E := fun l'' => X (wh l'') + ∑ l, wh l * βX l l'' with hγ
  refine ⟨γ, fun l'' => D.boundaryNormalization.add_mem (htt.2.1 _ (hwh l''))
    (D.boundaryNormalization.sum_mem fun l _ => D.boundaryNormalization.mul_mem (hwh l) (hβO l l'')), ?_, ?_⟩
  · have e3 : X (∑ l, wh l * ch.complement l) - ∑ l, γ l * ch.complement l =
        ∑ l, wh l * (X (ch.complement l) - ∑ l', βX l l' * ch.complement l') := by
      have ea : X (∑ l, wh l * ch.complement l) = ∑ l, (wh l * X (ch.complement l) + ch.complement l * X (wh l)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have eb : ∑ l, γ l * ch.complement l = ∑ l, ch.complement l * X (wh l) + ∑ l, wh l * ∑ l', βX l l' * ch.complement l' := by
        simp only [hγ, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
      rw [ea, eb, Finset.sum_add_distrib]
      simp only [mul_sub, Finset.sum_sub_distrib]
      abel
    rw [e3]
    exact TerminalCase.memMaxSqAddBoundary_sum _ fun l _ => TerminalCase.memMaxSqAddBoundary_mul_left (hwh l) (hXnl l)
  · intro l''
    have hXw : sharpResidue D (X (wh l'')) = bd.toAlgebroid.anchor g (sharpResidue D (wh l'')) :=
      ((hanc.2 (wh l'') (hwh l'') _ _ (sharpResidue_spec hV (hwh l'')) (sharpResidue_spec hV (htt.2.1 _ (hwh l''))))).symm
    have hcr : ∀ j, sharpResidue D (c j) = g j := fun j => sharpResidue_eq hV (hcO j) (hres j)
    have hbr : ∀ j l l', sharpResidue D (bb j l l') = bd.secondConnectionMatrix j l l' := fun j l l' => sharpResidue_eq hV (hbbO j l l') (hbbR j l l')
    rw [hγ]
    simp only
    rw [sharpResidue_add_of_mem_osharp hV (htt.2.1 _ (hwh l'')) (D.boundaryNormalization.sum_mem fun l _ => D.boundaryNormalization.mul_mem (hwh l) (hβO l l'')),
      sharpResidue_sum_of_mem_osharp hV _ fun l _ => D.boundaryNormalization.mul_mem (hwh l) (hβO l l''), hXw]
    simp only [nablaVec, Pi.add_apply, Matrix.vecMul, dotProduct, AlgebroidModule.connMatrixAt, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sharpResidue_mul_of_mem_osharp hV (hwh l) (hβO l l''), hβX]
    simp only
    rw [sharpResidue_sum_of_mem_osharp hV _ fun j _ => D.boundaryNormalization.mul_mem (hcO j) (hbbO j l l'')]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [sharpResidue_mul_of_mem_osharp hV (hcO j) (hbbO j l l''), hcr, hbr]

open Matrix in

theorem exists_exact_completion_of_unit_matrix (hV : D.IsValidWithoutGoodOrDensity n ρ) {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ}
    (hP : IsHomogeneousParameterCompletion D nl bl) (W : Matrix (Fin e') (Fin e') Ω) (hWK : ∀ i l, W i l ∈ D.residueField) (hWu : IsUnit W.det)
    (degV : Fin e' → KummerGradingGroup D) (hWdeg : ∀ i l, W i l ≠ 0 → gradingDegree D (bl l) = degV i) :
    ∃ (b : Fin e' → Fin e' → E) (bnew : Fin e' → Fin D.numBoundary → ℤ),
      (∀ i l, b i l ∈ D.boundaryNormalization) ∧ (∀ i l, IsResidue D (b i l) (W i l)) ∧
      IsHomogeneousParameterCompletion D (fun i => ∑ l, b i l * nl l) bnew ∧ (∀ l, gradingDegree D (bnew l) = degV l) := by
  classical
  obtain ⟨hreg, nb, lb, hnb, hlb, hspan, hdim⟩ := hP.isRegularSystem
  haveI := hreg
  haveI : IsLocalRing D.boundaryNormalization := inferInstance
  have hn0 : ∀ i, D.n i ≠ 0 := fun i h0 => by
    have hne := isPartOfRegularSystem_apply_ne_zero nb ⟨e', lb, hspan, by rw [Fintype.card_fin]; exact hdim⟩ i
    exact hne (Subtype.ext (by rw [hnb i, h0]; rfl))
  have hone : (1 : D.A) ∉ D.supportPrime := fun h => hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hlift : ∀ i l, ∃ c : E, c ∈ D.localRing ∧ IsResidue D c (W i l) ∧ (W i l = 0 → c = 0) := by
    intro i l
    by_cases h0 : W i l = 0
    · refine ⟨0, D.localRing.zero_mem, ?_, fun _ => rfl⟩
      rw [h0]
      have := isResidue_frac hV 0 1 hone
      simpa using this
    · obtain ⟨x, y, hy, hxy⟩ := exists_frac_of_mem_KT hV (hWK i l)
      refine ⟨(x : E) / (y : E), frac_mem_O hV x y hy, ?_, fun h => absurd h h0⟩
      rw [hxy]
      exact isResidue_frac hV x y hy
  choose b hbO hbres hb0 using hlift
  have hbs : ∀ i l, b i l ∈ D.boundaryNormalization := fun i l => TowerCharts.mem_boundaryNormalization_of_mem_O hV (hbO i l)
  set nnew : Fin e' → E := fun i => ∑ l, b i l * nl l with hnnew
  have hrow : ∀ i, ∃ l, W i l ≠ 0 := by
    intro i; by_contra h; push Not at h
    exact hWu.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i (fun l => h l))
  choose l0 hl0 using hrow
  set bnew : Fin e' → Fin D.numBoundary → ℤ := fun i => bl (l0 i) with hbnew
  have hbdeg : ∀ i, gradingDegree D (bnew i) = degV i := fun i => hWdeg i (l0 i) (hl0 i)
  choose kk hkk hnl using fun l => hP.isHomogeneous l
  have hhom : ∀ i, IsHomogeneousOfDegree D (bnew i) (nnew i) := by
    intro i
    refine ⟨∑ l, b i l * kk l * laurentMonomial D.n (bl l - bnew i), D.K.sum_mem fun l _ => ?_, ?_⟩
    · by_cases h : b i l = 0
      · rw [h, zero_mul, zero_mul]; exact D.K.zero_mem
      · have hQ : W i l ≠ 0 := fun h' => h (hb0 i l h')
        have hz := laurentMonomial_sub_mem_K_of_gradingDegree_eq hn0 ((hWdeg i l hQ).trans (hbdeg i).symm)
        exact D.K.mul_mem (D.K.mul_mem (TowerCharts.mem_K_of_mem_O hV (hbO i l)) (hkk l)) hz
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hnl l, mul_assoc (b i l * kk l), ← laurentMonomial_add_eq_mul hn0, sub_add_cancel, mul_assoc]
  have hmem : ∀ i, IsInMaximalIdeal D.boundaryNormalization (nnew i) := by
    intro i
    exact Finset.sum_induction _ (IsInMaximalIdeal D.boundaryNormalization) (fun a c ha hc => TerminalCase.isInMaximalIdeal_add ha hc)
      TerminalCase.isInMaximalIdeal_zero fun l _ => TerminalCase.isInMaximalIdeal_mul_left (hbs i l) (hP.mem_maxIdeal l)
  refine ⟨b, bnew, hbs, hbres, ⟨hhom, hmem, ?_⟩, hbdeg⟩
  set lb' : Fin e' → D.boundaryNormalization := fun i => ⟨nnew i, (hmem i).1⟩ with hlb'def
  refine ⟨hreg, nb, lb', hnb, fun i => rfl, ?_, hdim⟩
  set bM : Matrix (Fin e') (Fin e') D.boundaryNormalization := fun i l => ⟨b i l, hbs i l⟩ with hbM
  have hlb' : lb' = bM *ᵥ lb := by
    funext i
    apply Subtype.ext
    show nnew i = ((bM *ᵥ lb) i : E)
    rw [Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MulMemClass.coe_mul, hlb]
  have hdet : IsUnit bM.det := by
    apply isUnit_of_residueRingHom_ne_zero hV
    rw [RingHom.map_det]
    have : (residueRingHom hV).mapMatrix bM = W := by
      ext i l
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, residueRingHom_apply]
      exact sharpResidue_eq hV (hbs i l) (hbres i l)
    rw [this]; exact hWu.ne_zero
  have hlb_eq : lb = bM⁻¹ *ᵥ lb' := by
    rw [hlb', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [← hspan]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · obtain ⟨hz, hm⟩ := TerminalCase.isInMaximalIdeal_iff.1 (hmem i)
      exact hm
  · rw [← hspan, Ideal.span_le]
    rintro x (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · rw [hlb_eq]
      show (bM⁻¹ *ᵥ lb') l ∈ _
      rw [Matrix.mulVec, dotProduct]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

end Foliation.AllRanks.Local.LieAlgebroid
