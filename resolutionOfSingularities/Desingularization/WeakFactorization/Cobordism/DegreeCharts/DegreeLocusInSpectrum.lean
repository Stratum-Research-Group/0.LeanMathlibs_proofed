import Desingularization.WeakFactorization.Cobordism.DegreeCharts.TwistingFactor
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isUnitIn_map_of_over {i : K →ₐ[k] L} {R' : Subalgebra k L} {R : Subalgebra k K} (o : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R) {b : K}
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R' (i b) := by
  obtain ⟨hle, -⟩ := o
  obtain ⟨hbR, hb0, hbinv⟩ := hb
  refine ⟨hle (Subalgebra.mem_map.2 ⟨b, hbR, rfl⟩), (map_ne_zero i).2 hb0, ?_⟩
  rw [← map_inv₀]
  exact hle (Subalgebra.mem_map.2 ⟨b⁻¹, hbinv, rfl⟩)

theorem le_of_mem_spec {C R₂ T R' : Subalgebra k L} (hR2 : R₂ ∈ _root_.Desingularization.LogRegularModels.spec C) (hCT : C ≤ T) (hR2R : R₂ ≤ R')
    (hunit : ∀ t ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn R' t → _root_.Desingularization.LogRegularModels.IsUnitIn T t) : R₂ ≤ T := by
  obtain ⟨p, hp, rfl⟩ := hR2
  show Algebra.adjoin k _ ≤ T
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hbp, rfl⟩)
  · exact hCT hx
  · have hbT : (b : L) ∈ T := hCT b.2
    have hb0 : (b : L) ≠ 0 := by
      intro h0
      apply hbp
      have : b = 0 := Subtype.ext h0
      rw [this]
      exact p.zero_mem
    have hbL : (b : L) ∈ _root_.Desingularization.LogRegularModels.localizationAt C p :=
      Algebra.subset_adjoin (Set.mem_union_left _ b.2)
    have hinvL : (b : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt C p :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hbp, rfl⟩)
    exact (hunit _ hbT ⟨hR2R hbL, hb0, hR2R hinvL⟩).2.2

theorem mem_of_inv_mem {T R' : Subalgebra k L} (hTR : T ≤ R') (hunit : ∀ t ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn R' t → _root_.Desingularization.LogRegularModels.IsUnitIn T t) {v : L}
    (hv : v ∈ R') (h : v ∈ T ∨ v⁻¹ ∈ T) : v ∈ T := by
  rcases h with h | h
  · exact h
  · by_cases hv0 : v = 0
    · rw [hv0]
      exact T.zero_mem
    · have hu := (hunit _ h ⟨hTR h, inv_ne_zero hv0, by rw [inv_inv]; exact hv⟩).2.2
      rwa [inv_inv] at hu

variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private theorem mem_normalization_of_isIntegral_normalization {S : Subalgebra k L} {x : L}
    (hx : IsIntegral (_root_.Desingularization.LogRegularModels.normalization S) x) : x ∈ _root_.Desingularization.LogRegularModels.normalization S := by
  rw [_root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff]
  have hSN : S ≤ _root_.Desingularization.LogRegularModels.normalization S := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.le_normalize S
  let _ : Algebra S (_root_.Desingularization.LogRegularModels.normalization S) := (Subalgebra.inclusion hSN).toRingHom.toAlgebra
  have : IsScalarTower S (_root_.Desingularization.LogRegularModels.normalization S) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral S (_root_.Desingularization.LogRegularModels.normalization S) := ⟨fun y => by
    have hy : IsIntegral S (y : L) := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 y.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom S (_root_.Desingularization.LogRegularModels.normalization S) L) Subtype.val_injective).1 hy⟩
  exact isIntegral_trans x hx

theorem degreeLocus_subset_spec (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (hd : 0 < d) (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) :
    _root_.Desingularization.WeakFactorization.BirationalCobordism.basicOpen F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.WeakFactorization.BirationalCobordism.productWithProjectiveLine F.embedding F.gradingElement Y) (_root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) V d
        (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ⊆
      _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.WeakFactorization.BirationalCobordism.chartAlgebra F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l))) := by
  intro R' hR'
  obtain ⟨hR'B, ⟨R, hRV, hover⟩, hpow⟩ := hR'
  have hz : F.gradingElement ≠ 0 := by
    intro h0
    apply F.transcendental
    rw [h0]
    exact isAlgebraic_zero
  have hh : (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun l _ => mul_ne_zero ((map_ne_zero _).2 (hg0 l)) (pow_ne_zero _ hz))
  have hDC := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.degreeChart_le (F := F) (Y := Y) (a₀ := a₀) (b₀ := b₀) (J0 := J0) (Jinf := Jinf) (d := d)
    hVY hRV hover hh hpow
  obtain ⟨R0, hR0, j, hj, hj0, A1, rfl, hR'A1, hdomR0⟩ := hR'B
  have hR'loc := (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'A1).1
  have hA1R' := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'A1
  have hR'int : ∀ x : L, IsIntegral R' x → x ∈ R' := by
    obtain ⟨q, hq, hR'eq⟩ := hR'A1
    rw [hR'eq]
    exact _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hq
      (fun x hx => mem_normalization_of_isIntegral_normalization hx)
  rw [_root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.normalizedDegreeChart_eq]
  have hAR' := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.normalize_le hDC hR'int
  have hp : (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR' hR'loc).IsPrime := by
    unfold _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal
    exact Ideal.IsPrime.comap _
  have hTR' := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.localization_le hR'loc hAR'
  have hunit := fun t ht hu => _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.isUnitIn_localization (t := t) hR'loc hAR' ht hu
  have hAT := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR' hR'loc)
  have hDCT := (_root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.le_normalize _).trans hAT
  have hTint := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hp
    (fun x hx => mem_normalization_of_isIntegral_normalization hx)
  obtain ⟨R00, hR00Y, hR0spec, hover0⟩ := hR0
  have hR0R' : R0 ≤ R' := hdomR0.1
  have hR0loc : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0 := by
    rcases hR0spec with hs | hs
    · exact (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hs).1
    · exact (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hs).1
  have hover' : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R' R00 :=
    ⟨hover0.1.trans hdomR0.1, hover0.2.trans hdomR0.2⟩
  have hRY : R ∈ Y := hVY hRV
  have hR00R : R00 = R := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.base_unique H.is_variety F.embedding hR'loc hR00Y hRY hover' hover
  subst hR00R
  have hmapT : Subalgebra.map F.embedding R00 ≤
      _root_.Desingularization.LogRegularModels.localizationAt _ (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR' hR'loc) := by
    obtain ⟨q, hq, hReq⟩ := hRV
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have hx' := hx
    rw [hReq, _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq] at hx'
    obtain ⟨u, w, hw, rfl⟩ := hx'
    have hwunit : _root_.Desingularization.LogRegularModels.IsUnitIn R00 (w : K) := by
      rw [hReq]
      exact _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt hw
    have hwR' := isUnitIn_map_of_over hover hwunit
    have hwT := hDCT (_root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.map_le_degreeChart _ _ _ _ _ _ _ (Subalgebra.mem_map.2 ⟨(w : K), w.2, rfl⟩))
    have huT := hDCT (_root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.map_le_degreeChart _ _ _ _ _ _ _ (Subalgebra.mem_map.2 ⟨(u : K), u.2, rfl⟩))
    have hwinv := (hunit _ hwT hwR').2.2
    rw [map_div₀, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ huT hwinv
  have hpar := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.parameter_or_inv_mem_degreeChart H hVY hd a ha g hg hg0
  have hzcase : (F.gradingElement ∈ R0 ∨ F.gradingElement⁻¹ ∈ R0) ∧
      R0 ≤ _root_.Desingularization.LogRegularModels.localizationAt _ (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR' hR'loc) := by
    rcases hR0spec with hs | hs
    · have hC := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hs
      have hzR0 : F.gradingElement ∈ R0 := hC (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
      have hzT := mem_of_inv_mem hTR' hunit (hR0R' hzR0) (hpar.imp (fun h => hDCT h) (fun h => hDCT h))
      refine ⟨Or.inl hzR0, le_of_mem_spec hs ?_ hR0R' hunit⟩
      exact Algebra.adjoin_le (Set.union_subset (fun x hx => hmapT hx) (Set.singleton_subset_iff.2 hzT))
    · have hC := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hs
      have hzR0 : F.gradingElement⁻¹ ∈ R0 := hC (Algebra.subset_adjoin (Set.mem_union_right _ rfl))
      have hzT := mem_of_inv_mem hTR' hunit (hR0R' hzR0)
        (by rw [inv_inv]; exact (hpar.imp (fun h => hDCT h) (fun h => hDCT h)).symm)
      refine ⟨Or.inr hzR0, le_of_mem_spec hs ?_ hR0R' hunit⟩
      exact Algebra.adjoin_le (Set.union_subset (fun x hx => hmapT hx) (Set.singleton_subset_iff.2 hzT))
  obtain ⟨σ, hσ, hmem, hdiv⟩ := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.exists_twisting_factor H hV hVY hd a ha g hg hg0 hRV hover0
    (fun R₀ hR₀ hl => _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.base_unique H.is_variety F.embedding hR0loc hR₀ hRY hl hover0) hzcase.1
  have he0 : F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩ * σ ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (hg0 _)) (pow_ne_zero _ hz)) hσ
  have heG := hmem (a ⟨0, hd⟩) (ha _) (g ⟨0, hd⟩) ((hg ⟨0, hd⟩).2 R00 hRV)
  have hdivT := hdiv _ hzcase.2 hDCT
  have hX : ∀ f ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf R0,
      f / j ∈ _root_.Desingularization.LogRegularModels.localizationAt _ (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR' hR'loc) := by
    intro f hf
    have h1 := hdivT f hf
    have hejR' := hA1R' (_root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.le_normalize _ (Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, heG, rfl⟩)))
    have hjeT := hdivT j hj
    have hejT := mem_of_inv_mem hTR' hunit hejR' (Or.inr (by rw [inv_div]; exact hjeT))
    have hfj : f / j = f / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩ * σ) *
        (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩ * σ / j) := by
      rw [div_mul_div_comm, mul_comm f, mul_div_mul_left _ _ he0]
    rw [hfj]
    exact Subalgebra.mul_mem _ h1 hejT
  have hXT : Algebra.adjoin k (↑R0 ∪ (fun f => f / j) ''
      _root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf R0) ≤
      _root_.Desingularization.LogRegularModels.localizationAt _ (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR' hR'loc) := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hzcase.2 hx) ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact hX f hf
  have hA1T := _root_.Desingularization.WeakFactorization.Cobordism.DegreeCharts.normalize_le hXT hTint
  have hR'T := le_of_mem_spec hR'A1 hA1T le_rfl hunit
  exact ⟨_, hp, le_antisymm hR'T hTR'⟩

end Desingularization.WeakFactorization.Cobordism.DegreeCharts
