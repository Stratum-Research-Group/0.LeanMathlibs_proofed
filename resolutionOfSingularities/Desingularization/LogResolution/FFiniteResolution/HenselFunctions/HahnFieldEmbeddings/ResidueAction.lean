import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemExistence
import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies
open Set Cardinal
universe v

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem algebraicIndependent_of_ringHom_compat {κ R S : Type*} [Field κ] [Field R] [Field S] [Algebra R κ] [Algebra S κ] (e : R →+* S)
    (he : ∀ r, algebraMap S κ (e r) = algebraMap R κ r) {ι : Type*} {a : ι → κ}
    (H : AlgebraicIndependent S a) : AlgebraicIndependent R a :=
  AlgebraicIndependent.of_ringHom_of_comp_eq e (RingHom.id κ) (x := a) H e.injective
    (RingHom.ext fun r => he r)

theorem not_isRkFinite_univ_of_card_lt {F κ : Type v} [Field F] [Field κ] [Algebra F κ] (hκ : ℵ₀ < Cardinal.mk κ)
    (hF : Cardinal.mk F < Cardinal.mk κ) : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid F κ).IsRkFinite univ := by
  intro h
  obtain ⟨s, hs⟩ := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid F κ).exists_isBase
  have hsf : s.Finite := h.finite_of_indep_subset hs.indep (subset_univ _)
  have hb : IsTranscendenceBasis F ((↑) : s → κ) := hs
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range ((↑) : s → κ))) κ := hb.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin F (range ((↑) : s → κ))) κ
  have h2 : Cardinal.mk (Algebra.adjoin F (range ((↑) : s → κ))) ≤
      Cardinal.mk (MvPolynomial s F) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact Cardinal.mk_le_of_surjective (MvPolynomial.aeval ((↑) : s → κ)).rangeRestrict_surjective
  have h3 := MvPolynomial.cardinalMk_le_max (σ := s) (R := F)
  have h4 : Cardinal.mk s < ℵ₀ := hsf.lt_aleph0
  have h5 : max (max (Cardinal.mk F) (Cardinal.mk s)) ℵ₀ < Cardinal.mk κ :=
    max_lt (max_lt hF (h4.trans hκ)) hκ
  exact lt_irrefl _ ((h1.trans (max_le (h2.trans h3) (le_max_right _ _))).trans_lt h5)

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}

variable (ι₀) in
noncomputable def residueAction : isometriesFixingResidue k κ ι₀.fieldRange →* (κ ≃ₐ[ι₀.fieldRange] κ) where
  toFun σ := AlgEquiv.ofRingEquiv (f := (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))).toRingEquiv) fun c => σ.2 c c.2
  map_one' := AlgEquiv.ext fun c => by
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut ((1 : isometriesFixingResidue k κ ι₀.fieldRange) : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c = c
    rw [Subgroup.coe_one, map_one]
    rfl
  map_mul' a b := AlgEquiv.ext fun c => by
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut ((a * b : isometriesFixingResidue k κ ι₀.fieldRange) : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (a : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (b : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c)
    rw [Subgroup.coe_mul, map_mul]
    rfl

theorem residueAction_apply (σ : isometriesFixingResidue k κ ι₀.fieldRange) (c : κ) : residueAction ι₀ σ c = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c := rfl

theorem exists_eq_pointClass (y : PointClassOver K v ι₀) : ∃ Q hQ h, y = pointClass v Q hQ h := by
  obtain ⟨_, Q, hQ, rfl, h⟩ := y
  exact ⟨Q, hQ, h, rfl⟩

noncomputable def gradedClass (y : PointClassOver K v ι₀) : GradedClassOver K v ι₀ := ⟨residueClass y.1, by
  obtain ⟨Q, hQ, e, h⟩ := y.2
  exact ⟨Q, hQ, by rw [e, residueClass_mkPointClassOver], h⟩⟩

theorem coe_gradedClass (y : PointClassOver K v ι₀) : (gradedClass y).1 = residueClass y.1 := rfl

theorem mem_residueFieldOfClass_of_mem_fieldRange (x : GradedClassOver K v ι₀) (c : κ) (hc : c ∈ ι₀.fieldRange) : c ∈ residueFieldOfClass x.1 := by
  obtain ⟨Q, hQ, e, h⟩ := x.2
  obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  rw [e]
  exact ⟨algebraMap g K c, (h c).1, (h c).2.symm⟩

noncomputable def residueIntermediateField (x : GradedClassOver K v ι₀) : IntermediateField ι₀.fieldRange κ :=
  (residueFieldOfClass x.1).toSubfield.toIntermediateField fun c => mem_residueFieldOfClass_of_mem_fieldRange x c c.2

theorem coe_residueIntermediateField (x : GradedClassOver K v ι₀) : (residueIntermediateField x : Set κ) = residueFieldOfClass x.1 := rfl

def residueFieldToIntermediate (x : GradedClassOver K v ι₀) : residueFieldOfClass x.1 →+* residueIntermediateField x where
  toFun c := ⟨c.1, c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def intermediateToResidueField (x : GradedClassOver K v ι₀) : residueIntermediateField x →+* residueFieldOfClass x.1 where
  toFun c := ⟨c.1, c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem algebraicIndependent_residueIntermediateField_iff {x : GradedClassOver K v ι₀} {ι : Type*} {a : ι → κ} :
    AlgebraicIndependent (residueIntermediateField x) a ↔ AlgebraicIndependent (residueFieldOfClass x.1) a :=
  ⟨algebraicIndependent_of_ringHom_compat (residueFieldToIntermediate x) fun _ => rfl, algebraicIndependent_of_ringHom_compat (intermediateToResidueField x) fun _ => rfl⟩

theorem mem_isometriesFixingResidue_of_mem_grTrivialAut {σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hσ : (σ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    σ ∈ isometriesFixingResidue k κ ι₀.fieldRange := fun c _ => by rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hσ]; rfl

variable (ι₀) in
def gpSubgroup : Subgroup (isometriesFixingResidue k κ ι₀.fieldRange) where
  carrier := {σ | ((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  one_mem' := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).one_mem
  mul_mem' ha hb := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).mul_mem ha hb
  inv_mem' ha := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).inv_mem ha

theorem gpSubgroup_normal : (gpSubgroup ι₀).Normal :=
  ⟨fun n hn σ => (inferInstance : ((Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).subgroupOf (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))).Normal).conj_mem
    (n : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hn (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))⟩

theorem exists_smul_eq_self_residueAction_eq [IsAlgClosed κ] (y : PointClassOver K v ι₀) (τ : κ ≃ₐ[ι₀.fieldRange] κ)
    (h : ∀ c ∈ residueIntermediateField (gradedClass y), τ c = c) : ∃ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y = y ∧ residueAction ι₀ σ = τ := by
  obtain ⟨σ, h1, h2⟩ := exists_isometricAut_residueAut_eq y.1 (τ.restrictScalars k) h
  exact ⟨⟨σ, fun c hc => by rw [h2]; exact τ.commutes ⟨c, hc⟩⟩, Subtype.ext h1,
    AlgEquiv.ext fun c => by rw [residueAction_apply, h2]; rfl⟩

theorem mem_residueIntermediateField_of_mem_fieldRange {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) (c : κ) (hc : c ∈ ι₀.fieldRange) :
    c ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q := by
  obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  exact ⟨algebraMap g K c, (h c).1, (h c).2.symm⟩

noncomputable def residueFieldOfPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) : IntermediateField ι₀.fieldRange κ :=
  (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q).toSubfield.toIntermediateField fun c => mem_residueIntermediateField_of_mem_fieldRange h c c.2

theorem exists_algEquiv_coeff_zero_eq_of_norm_eq [IsAlgClosed κ] {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖) (hP : HasResidueMap ι₀ P)
    (hQ : HasResidueMap ι₀ Q) (hfin : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)) :
    ∃ τ : κ ≃ₐ[ι₀.fieldRange] κ, ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0) := by
  have hw : ∀ x : residueFieldOfPoint hP, ∃ c : κ, ∀ f, ‖P f‖ ≤ 1 → (x : κ) = (P f).coeff 0 → c = (Q f).coeff 0 := by
    rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := (hx : x ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
    refine ⟨_, fun g hg e => Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one (x := Q f) ?_⟩
    rw [← map_sub, hn, map_sub]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq hf hg e
  choose s hs using hw
  have ha : ∀ a, s (algebraMap ι₀.fieldRange _ a) = algebraMap ι₀.fieldRange κ a := fun a => by
    obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 a.2
    rw [hs _ (algebraMap g K c) (hP c).1 (by rw [(hP c).2]; exact hc.symm), (hQ c).2]
    exact hc
  let σ : residueFieldOfPoint hP →ₐ[ι₀.fieldRange] κ :=
    { toFun := s
      map_one' := by simpa using ha 1
      map_zero' := by simpa using ha 0
      commutes' := ha
      map_mul' := fun x y => by
        obtain ⟨f, hf, e⟩ := (x.2 : (x : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        obtain ⟨g, hg, e'⟩ := (y.2 : (y : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        rw [hs x f hf e, hs y g hg e', hs (x * y) (f * g), map_mul, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul] <;>
          simp only [hn, hf, hg, map_mul]
        · exact (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).mul_mem hf hg
        · rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hf hg, ← e, ← e']
          rfl
      map_add' := fun x y => by
        obtain ⟨f, hf, e⟩ := (x.2 : (x : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        obtain ⟨g, hg, e'⟩ := (y.2 : (y : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        rw [hs x f hf e, hs y g hg e', hs (x + y) (f + g), map_add, Desingularization.AbsorbingWords.RealHahnSeries.coeff_add] <;>
          simp only [map_add]
        · exact (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).add_mem hf hg
        · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add, ← e, ← e']
          rfl }
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.exists_algEquiv_comp_eq (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.trdeg_finite_of_isRkFinite (residueFieldOfPoint hP).val Subtype.val_injective
    (by rwa [show range (residueFieldOfPoint hP).val = (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P : Set κ) from Subtype.range_coe])) (residueFieldOfPoint hP).val σ
    Subtype.val_injective (σ : residueFieldOfPoint hP →+* κ).injective
  exact ⟨τ, fun f hf => ((hτ ⟨_, f, hf, rfl⟩).trans (hs _ f hf rfl)).symm⟩

theorem exists_smul_eq [IsAlgClosed κ]
    (hfin : ∀ Q, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → HasResidueMap ι₀ Q → (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q))
    (y y' : PointClassOver K v ι₀) : ∃ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y = y' := by
  obtain ⟨P, hP, hPg, rfl⟩ := exists_eq_pointClass y
  obtain ⟨Q, hQ, hQg, rfl⟩ := exists_eq_pointClass y'
  have h : ∀ f, ‖Q f‖ = ‖P f‖ := fun f => (hQ f).trans (hP f).symm
  obtain ⟨τ, hτ⟩ := exists_algEquiv_coeff_zero_eq_of_norm_eq h hPg hQg (hfin P hP hPg)
  obtain ⟨σ, h1, h2⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isometricAut_smul_embeddingClass_eq h (τ.restrictScalars k) hτ
  exact ⟨⟨σ, fun c hc => by rw [h2]; exact τ.commutes ⟨c, hc⟩⟩, Subtype.ext (Subtype.ext h1)⟩

theorem hasResidueMap_of_isTransformedEmbedding {N : ℕ} {E : Type*} [NormedField E] [Algebra k E] {T : Desingularization.AbsorbingWords.GaussFamily k E v N} {b : Bool}
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hlink : ∀ c : g, ‖T.Φ (T.ι (algebraMap g K c)) - T.ι (algebraMap g K c)‖ < 1)
    (hm : T.IsTransformedEmbedding b a' Q Q') (hQ : HasResidueMap ι₀ Q) : HasResidueMap ι₀ Q' := by
  obtain ⟨j, hj, h1, -, h2⟩ := hm
  have key : ∀ c : g, ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ < 1 := fun c => by
    rw [h2, ← h1, ← map_sub, hj]
    cases b
    · have e := T.norm_Φ (T.Φ.symm (T.ι (algebraMap g K c)) - T.ι (algebraMap g K c))
      rw [map_sub, AlgEquiv.apply_symm_apply] at e
      simp only [Bool.false_eq_true, if_false]
      rw [← e, norm_sub_rev]
      exact hlink c
    · simpa using hlink c
  intro c
  have hc := key c
  refine ⟨?_, ?_⟩
  · calc ‖Q' (algebraMap g K c)‖
        = ‖Q (algebraMap g K c) + (Q' (algebraMap g K c) - Q (algebraMap g K c))‖ := by
          rw [add_sub_cancel]
      _ ≤ max ‖Q (algebraMap g K c)‖ ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hQ c).1 hc.le
  · rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one hc, (hQ c).2]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
