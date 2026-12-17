import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.NormalityAndProductWithLine
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.IdealsAreInvariant
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

private theorem rg_isUnitIn_comap (i : K →ₐ[k] L) {O : Subalgebra k L} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.comap i O) x ↔ _root_.Desingularization.LogRegularModels.IsUnitIn O (i x) := by
  simp only [_root_.Desingularization.LogRegularModels.IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

private theorem rg_isUnitIn_map (i : K →ₐ[k] L) {R : Subalgebra k K} {x : K} (hx : x ∈ R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.map i R) (i x) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R x :=
  isUnitIn_map_iff_of_over i (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl _) hx

private theorem rg_dominates_comap (i : K →ₐ[k] L) {O R' : Subalgebra k L} {R : Subalgebra k K}
    (hO : _root_.Desingularization.LogRegularModels.Dominates O R') (ho : Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R) : _root_.Desingularization.LogRegularModels.Dominates (Subalgebra.comap i O) R := by
  have d : _root_.Desingularization.LogRegularModels.Dominates O (Subalgebra.map i R) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hO ho
  refine ⟨fun x hx => d.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  intro x hx
  have hx' : x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x := hx
  have hmap : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (Subalgebra.map i R) :=
    show i x ∈ Subalgebra.map i R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.map i R) (i x) from
      ⟨Subalgebra.mem_map.2 ⟨x, hx'.1, rfl⟩, fun hu => hx'.2 ((rg_isUnitIn_map i hx'.1).1 hu)⟩
  have hm : i x ∈ O ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn O (i x) := d.2 hmap
  exact show x ∈ Subalgebra.comap i O ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.comap i O) x from
    ⟨hm.1, fun hu => hm.2 ((rg_isUnitIn_comap i).1 hu)⟩

private theorem rg_dominates_of_le {E : Type u} [Field E] [Algebra k E] {S A B : Subalgebra k E}
    (hSA : _root_.Desingularization.LogRegularModels.Dominates S A) (hSB : _root_.Desingularization.LogRegularModels.Dominates S B) (hBA : B ≤ A) : _root_.Desingularization.LogRegularModels.Dominates A B := by
  refine ⟨hBA, fun x hx => ?_⟩
  have hx' : x ∈ B ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn B x := hx
  have hS : x ∈ S ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S x := hSB.2 hx
  exact show x ∈ A ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn A x from
    ⟨hBA hx'.1, fun hu => hS.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hSA.1 hu)⟩

private theorem rg_liesOver_of_comap (i : K →ₐ[k] L) {R : Subalgebra k L} {R1 : Subalgebra k K}
    (h : _root_.Desingularization.LogRegularModels.Dominates (Subalgebra.comap i R) R1) : Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R R1 := by
  show _root_.Desingularization.LogRegularModels.Dominates R (Subalgebra.map i R1)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact h.1 hx
  · have hy' : y ∈ Subalgebra.map i R1 ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.map i R1) y := hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy'.1
    have hnu : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R1 :=
      show x ∈ R1 ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R1 x from ⟨hx, fun hu => hy'.2 ((rg_isUnitIn_map i hx).2 hu)⟩
    have hc : x ∈ Subalgebra.comap i R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.comap i R) x := h.2 hnu
    exact show i x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (i x) from
      ⟨hc.1, fun hu => hc.2 ((rg_isUnitIn_comap i).2 hu)⟩

private theorem rg_isLocal_comap (i : K →ₐ[k] L) {R : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Subalgebra.comap i R) := by
  intro x hx
  rcases hl (i x) hx with h | h
  · exact Or.inl ((rg_isUnitIn_comap i).2 h)
  · refine Or.inr ((rg_isUnitIn_comap i).2 ?_)
    simpa [map_sub, map_one] using h

private theorem rg_le_normalization {E : Type u} [Field E] [Algebra k E] (A : Subalgebra k E) :
    A ≤ _root_.Desingularization.LogRegularModels.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

private theorem rg_eq_of_liesOver (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y)
    {R : Subalgebra k L} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ Y) (h₂ : R₂ ∈ Y)
    (o₁ : Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R R₁) (o₂ : Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R R₂) : R₁ = R₂ := by
  obtain ⟨O, hO, hOR⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isValuationSubalgebra_dominates k hl
  refine hY.2 R₁ h₁ R₂ h₂ (Subalgebra.comap i O) (fun x => ?_) (rg_dominates_comap i hOR o₁) (rg_dominates_comap i hOR o₂)
  rcases hO (i x) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [Subalgebra.mem_comap, map_inv₀]; exact h)

theorem isRegularLocalRing_of_coordinate_div_mem (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hX : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I)) {R : Subalgebra k L}
    (h : R ∈ blowupOfProduct F.embedding F.gradingElement Y I) (hzi : F.gradingElement⁻¹ ∉ R) {RY : Subalgebra k K} (hRY : RY ∈ Y) (ho : LiesOver F.embedding R RY)
    {g : K} (hg : g ∈ I RY) (hg0 : g ≠ 0) (hzg : F.gradingElement / F.embedding g ∈ R) (hfg : ∀ f ∈ I RY, F.embedding f / F.embedding g ∈ R) :
    IsRegularLocalRing R := by
  classical
  have hRb : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
      (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) := h
  have hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (mem_normalizedBlowup_spec hRb).1
  obtain ⟨R₀, hR₀, j, hj, hj0, hRC, hRR₀⟩ := mem_normalizedBlowup_chart_spec hRb
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hRnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_normalize hSP _) hRC
  have hgi : F.embedding g ≠ 0 := (map_ne_zero _).2 hg0
  have hgRY : g ∈ RY := ideal_subset_of_isCoherentIdeal I hY hI hRY hg
  
  have hadjS : Algebra.adjoin k ((RY : Set K) ∪ (fun f => f / g) '' I RY) ≤ Subalgebra.comap F.embedding R := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact ho.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
    · show F.embedding (f / g) ∈ R
      rw [map_div₀]
      exact hfg f hf
  have hA1S := normalize_le_of_le_of_isNormal hadjS (Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup.isNormal_comap F.embedding hRnorm)
  obtain ⟨R1, ⟨hR1, hSR1⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates (rg_isLocal_comap F.embedding hl) hA1S
  have hadjR1 : Algebra.adjoin k ((RY : Set K) ∪ (fun f => f / g) '' I RY) ≤ R1 :=
    (rg_le_normalization _).trans (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR1)
  have hRYR1 : RY ≤ R1 := fun x hx => hadjR1 (Algebra.subset_adjoin (Or.inl hx))
  have hfgR1 : ∀ f ∈ I RY, f / g ∈ R1 := fun f hf => hadjR1 (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hSRY := rg_dominates_comap F.embedding (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl R) ho
  have hR1X : R1 ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I :=
    ⟨RY, hRY, g, hg, hg0, _, rfl, hR1, rg_dominates_of_le hSR1 hSRY hRYR1⟩
  have : IsRegularLocalRing R1 := hX R1 hR1X
  have hoR1 : Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R R1 := rg_liesOver_of_comap F.embedding hSR1
  
  have htr := transcendental_coordinate_div F hg0
  have hB : adjoinElement F.embedding R1 (F.gradingElement / F.embedding g) =
      Algebra.adjoin k (↑(Subalgebra.map F.embedding R1) ∪ Set.range (fun _ : Fin 1 => F.gradingElement / F.embedding g)) := rfl
  have hmapB : ∀ x ∈ R1, F.embedding x ∈ adjoinElement F.embedding R1 (F.gradingElement / F.embedding g) :=
    fun x hx => by rw [hB]; exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
  have hvB : F.gradingElement / F.embedding g ∈ adjoinElement F.embedding R1 (F.gradingElement / F.embedding g) := by
    rw [hB]; exact Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)
  have hBR : adjoinElement F.embedding R1 (F.gradingElement / F.embedding g) ≤ R := by
    rw [hB, Algebra.adjoin_le_iff]
    rintro y (hy | ⟨_, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hSR1.1 hx
    · exact hzg
  
  have hR1norm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R1 := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_normalize hSP _) hR1
  have hspR1 : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField R1 := by
    obtain ⟨s, -, -, hs, hYs⟩ := hY.1
    have hmem : RY ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hYs ▸ hRY
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨A, hA, hRYA⟩ := hmem
    exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spansFractionField_mono ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRYA).trans hRYR1) (hs A hA).2.1
  have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hspR1
  have : IsIntegrallyClosed R1 := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isIntegrallyClosed_of_isNormal inferInstance hR1norm
  have hind : AlgebraicIndependent F.embedding.fieldRange (fun _ : Fin 1 => F.gradingElement / F.embedding g) :=
    algebraicIndependent_unique_type_iff.2 htr
  have : IsIntegrallyClosed (MvPolynomial (Fin 1) R1) := Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.isIntegrallyClosed_mvPolynomial_fin R1 1
  have : IsIntegrallyClosed (adjoinElement F.embedding R1 (F.gradingElement / F.embedding g)) :=
    IsIntegrallyClosed.of_equiv (Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mvPolynomialEquivAdjoinVars F.embedding R1 _ hind)
  have hspB : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (adjoinElement F.embedding R1 (F.gradingElement / F.embedding g)) :=
    Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.spansFractionField_adjoinVars F.embedding hspR1 (fun _ : Fin 1 => F.gradingElement / F.embedding g)
      (adjoin_range_coordinate_div_eq_top F hg0)
  have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hspB
  have hBnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (adjoinElement F.embedding R1 (F.gradingElement / F.embedding g)) := fun x hx => by
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff
      (R := adjoinElement F.embedding R1 (F.gradingElement / F.embedding g)) (K := L)).1 hx
    exact y.2
  
  obtain ⟨B', ⟨hB', hRB'⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hl hBR
  have hBB' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hB'
  have hlB' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra B' := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hB').1
  have hB'norm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal B' := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec hBnorm hB'
  
  have hl₀ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_productWithLine _ _ _ hR₀
  obtain ⟨RY', hRY', hsp₀, ho₀'⟩ := hR₀
  have hYeq : RY' = RY := rg_eq_of_liesOver F.embedding hY hl hRY' hRY (liesOver_of_dominates _ hRR₀ ho₀') ho
  rw [hYeq] at hsp₀ ho₀'
  rcases hsp₀ with hsp₀ | hsp₀
  swap
  · exact absurd (hRR₀.1 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hsp₀ (Algebra.subset_adjoin (Or.inr rfl)))) hzi
  have hz₀ : F.gradingElement ∈ R₀ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hsp₀ (Algebra.subset_adjoin (Or.inr rfl))
  have hA0B : Algebra.adjoin k (↑(Subalgebra.map F.embedding RY) ∪ {F.gradingElement}) ≤
      adjoinElement F.embedding R1 (F.gradingElement / F.embedding g) := by
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hmapB x (hRYR1 hx)
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      have hm := Subalgebra.mul_mem _ hvB (hmapB g (hRYR1 hgRY))
      rwa [div_mul_cancel₀ _ hgi] at hm
  have hR₀B' : R₀ ≤ B' := by
    obtain ⟨R'', ⟨hR''s, hB'R''⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hlB' (hA0B.trans hBB')
    have heq := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hl (hA0B.trans hBR)).unique ⟨hsp₀, hRR₀⟩
      ⟨hR''s, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hRB' hB'R''⟩
    rw [heq]
    exact hB'R''.1
  
  have key : ∀ y ∈ Submodule.span R₀ ({F.gradingElement} ∪ F.embedding '' I RY), y / F.embedding g ∈ B' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem s hs =>
      rcases hs with hs | ⟨f, hf, rfl⟩
      · rw [Set.mem_singleton_iff] at hs
        rw [hs]
        exact hBB' hvB
      · rw [← map_div₀]
        exact hBB' (hmapB _ (hfgR1 f hf))
    | zero => rw [zero_div]; exact Subalgebra.zero_mem _
    | add a b _ _ ha hb => rw [add_div]; exact Subalgebra.add_mem _ ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def, mul_div_assoc]
      exact Subalgebra.mul_mem _ (hR₀B' r.2) ha
  have hq : ∀ x ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀,
      x / F.embedding g ∈ B' := fun x hx => by
    have hx' := gradedCenter_subset_spanIn F I hY hl₀ hRY ho₀' hz₀ hx
    simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx'
    exact key x hx'
  have hig := map_mem_gradedCenter F I hRY ho₀' hz₀ hg
  have hgj : F.embedding g / j ∈ R :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRC (rg_le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨_, hig, rfl⟩)))
  have hjg : j / F.embedding g ∈ B' := hq j hj
  have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn B' (j / F.embedding g) := by
    by_contra hn
    have hnu : j / F.embedding g ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (j / F.embedding g) :=
      hRB'.2 (show j / F.embedding g ∈ B' ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn B' (j / F.embedding g) from ⟨hjg, hn⟩)
    exact hnu.2 (show _ ∧ _ ∧ _ from ⟨hnu.1, div_ne_zero hj0 hgi, by rw [inv_div]; exact hgj⟩)
  have hgjB' : F.embedding g / j ∈ B' := by
    have h3 := hunit.2.2
    rwa [inv_div] at h3
  have hadjB' : Algebra.adjoin k (↑R₀ ∪ (fun f => f / j) ''
      gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R₀) ≤ B' := by
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hR₀B' hy
    · have hxj : x / j = x / F.embedding g * (F.embedding g / j) := by field_simp
      show x / j ∈ B'
      rw [hxj]
      exact Subalgebra.mul_mem _ (hq x hx) hgjB'
  have hRsB' : R ∈ _root_.Desingularization.LogRegularModels.spec B' :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hRC (normalize_le_of_le_of_isNormal hadjB' hB'norm) hRB'.1
  exact isRegularLocalRing_of_over F.embedding htr (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_trans hB' hRsB') hoR1

theorem isRegularLocalRing_of_one_mem_exceptionalIdeal (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hYr : IsRegularSpace Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hX : IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I)) {R : Subalgebra k L}
    (h : R ∈ blowupOfProduct F.embedding F.gradingElement Y I) (h1 : (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R) : IsRegularLocalRing R := by
  rcases (one_mem_exceptionalIdeal_iff F I hY h).1 h1 with hz | ⟨RY, hRY, ho, g, hg, hg0, hzg, hfg⟩
  · exact regular_product F hYr R (mem_productWithLine_of_inv_mem F I hY hI h hz)
  · by_cases hzi : F.gradingElement⁻¹ ∈ R
    · exact regular_product F hYr R (mem_productWithLine_of_inv_mem F I hY hI h hzi)
    · exact isRegularLocalRing_of_coordinate_div_mem F I hY hI hX h hzi hRY ho hg hg0 hzg hfg

end
end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
