import Desingularization.WeakFactorization.FreeFactorSplitting.ChartOfWeightKernelFace
import Desingularization.WeakFactorization.FreeFactorSplitting.RootClosedMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.FreeFactorSplitting
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood

universe u

theorem isUnitIn_of_dominates {k K : Type u} [Field k] [Field K] [Algebra k K] {R₃ R'' : Subalgebra k K}
    (hd : _root_.Desingularization.LogRegularModels.Dominates R'' R₃) {u : K} (hu : u ∈ R₃) (hu' : _root_.Desingularization.LogRegularModels.IsUnitIn R'' u) : _root_.Desingularization.LogRegularModels.IsUnitIn R₃ u := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at hd
  by_contra h
  have hmem : u ∈ _root_.Desingularization.LogRegularModels.nonUnits R₃ := by
    simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq]
    exact ⟨hu, h⟩
  have h2 := hd.2 hmem
  simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq] at h2
  exact h2.2 hu'

private theorem tpl_rootClosed_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A R' : Subalgebra k K} (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec A) :
    ∀ (y : K) (m : ℕ), 0 < m → y ^ m ∈ R' → y ∈ R' := by
  obtain ⟨p, hp, rfl⟩ := hR'
  intro y m hm hy
  refine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hp hA y ?_
  refine ⟨Polynomial.X ^ m - Polynomial.C (⟨y ^ m, hy⟩ : _root_.Desingularization.LogRegularModels.localizationAt A p),
    Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
  simp

private theorem tpl_le_of_isLocalizationOf {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A X R' R'' : Subalgebra k K}
    (hAX : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A X)
    (hA : A ≤ R'') (hX : X ≤ R') (hd : _root_.Desingularization.LogRegularModels.Dominates R' R'') : X ≤ R'' := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hAX.2 x hx
  have hbu' : _root_.Desingularization.LogRegularModels.IsUnitIn R'' b :=
    isUnitIn_of_dominates hd (hA hb) (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hX hbu)
  rw [div_eq_mul_inv]
  exact R''.mul_mem (hA ha) hbu'.2.2

private theorem tpl_exists_interior {n : ℕ} {Q : AddSubmonoid (Fin n → ℤ)} (hQ : Q.FG) :
    ∃ a₀ ∈ Q, ∀ a ∈ Q, ∃ N : ℕ, N • a₀ - a ∈ Q := by
  classical
  obtain ⟨s, rfl, -⟩ := AddSubmonoid.FG.exists_minimal_closure_eq hQ
  refine ⟨∑ t ∈ s, t, AddSubmonoid.sum_mem _ (fun t ht => AddSubmonoid.subset_closure ht), ?_⟩
  refine exists_nsmul_sub_mem_of_mem_closure ?_
  intro t ht
  refine ⟨1, ?_⟩
  rw [one_smul, ← Finset.sum_erase_eq_sub (Finset.mem_coe.1 ht)]
  exact AddSubmonoid.sum_mem _
    (fun t' ht' => AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_of_mem_erase ht')))

theorem toric_point_lift_spec {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
    {R : Subalgebra k K} {D J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D) {R' : Subalgebra k K} (hS : C.IsSmoothAt C.center)
    {S : Set (Fin C.dim → ℤ)} (hSf : S.Finite) (hSQ : S ⊆ T.faceMonoid) (hJ : J R = _root_.Desingularization.LogRegularModels.spanIn R (C.monomial '' S))
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R} J) :
    _root_.Desingularization.LogRegularModels.Dominates R' R ∧ ∃ Q0' : AddSubmonoid (Fin C.dim → ℤ), T.faceMonoid ≤ Q0' ∧ Q0'.FG ∧
      (∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0' → a ∈ Q0') ∧ (∀ q ∈ Q0', C.weight q = 0) ∧
      (∀ q ∈ Q0', ∀ j ∈ T.freeCoords, q j = 0) ∧
      (∀ a₀ ∈ T.faceMonoid, (∀ a ∈ T.faceMonoid, ∃ N : ℕ, N • a₀ - a ∈ T.faceMonoid) → ∀ a ∈ Q0', ∃ N : ℕ, N • a₀ - a ∈ Q0') ∧
      (∀ q ∈ Q0', _root_.Desingularization.LogRegularModels.IsUnitIn R' (C.monomial q) → -q ∈ Q0') ∧
      R' ∈ _root_.Desingularization.LogRegularModels.spec (C.adjoinMonomials ((Q0' ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) :
        AddSubmonoid (Fin C.dim → ℤ)) : Set (Fin C.dim → ℤ))) := by
  classical
  obtain ⟨R0, hR0, j, hjJ, hj0, A, hA, hR'A, hdom⟩ := hR'
  rw [Set.mem_singleton_iff] at hR0
  subst hR0
  subst hA
  have hRspec := T.mem_spec
  have hBR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRspec
  have hcenterR : C.center ≤ R0 := fun x hx =>
    hBR (Algebra.subset_adjoin (Set.mem_union_left _ hx))
  have hmonoR : ∀ q ∈ T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))),
      C.monomial q ∈ R0 := fun q hq =>
    hBR (Algebra.subset_adjoin (Set.mem_union_right _ ⟨q, hq, rfl⟩))
  have hRR' : R0 ≤ R' := hdom.1
  have hR'loc := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'A).1
  have hAint : ∀ x : K, IsIntegral (_root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k (↑R0 ∪ (fun f => f / j) '' J R0))) x →
      x ∈ _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k (↑R0 ∪ (fun f => f / j) '' J R0)) :=
    fun x hx => mem_normalization_of_isIntegral _ hx
  have hroot := tpl_rootClosed_of_mem_spec hAint hR'A
  have hdivR' : ∀ f ∈ J R0, f / j ∈ R' := fun f hf =>
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'A (le_normalization _
      (Algebra.subset_adjoin (Set.mem_union_right _ ⟨f, hf, rfl⟩)))
  have hJspan : ∀ {f : K}, f ∈ J R0 → f ∈ Submodule.span R0 (C.monomial '' S) := by
    intro f hf
    rw [hJ] at hf
    exact hf
  have hmS : ∀ s ∈ S, C.monomial s ∈ J R0 := by
    intro s hs
    rw [hJ]
    exact Submodule.subset_span ⟨s, hs, rfl⟩
  
  obtain ⟨s0, hs0S, hs0u⟩ : ∃ s0 ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R' (C.monomial s0 / j) := by
    by_contra hno
    push Not at hno
    have key : ∀ f ∈ Submodule.span R0 (C.monomial '' S),
        f / j ∈ Submodule.span R' (_root_.Desingularization.LogRegularModels.nonUnits R') := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, rfl⟩ := hx
        apply Submodule.subset_span
        simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq]
        exact ⟨hdivR' _ (hmS s hs), hno s hs⟩
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_div]
        exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have : (r • x) / j = (⟨(r : K), hRR' r.2⟩ : R') • (x / j) := by
          simp only [Subalgebra.smul_def, smul_eq_mul]
          ring
        rw [this]
        exact Submodule.smul_mem _ _ hx
    have h1 := key j (hJspan hjJ)
    rw [div_self hj0] at h1
    have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.nonUnits R') := h1
    rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hR'loc] at h1'
    simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq] at h1'
    exact h1'.2 ⟨R'.one_mem, one_ne_zero, by simp⟩
  have hratio : ∀ s ∈ S, C.monomial (s - s0) ∈ R' := by
    intro s hs
    rw [monomial_sub]
    have hne := monomial_ne_zero C s0
    have : C.monomial s / C.monomial s0 = (C.monomial s / j) * (C.monomial s0 / j)⁻¹ := by
      field_simp
    rw [this]
    exact R'.mul_mem (hdivR' _ (hmS s hs)) hs0u.2.2
  have hQ0R' : ∀ q ∈ T.faceMonoid, C.monomial q ∈ R' := fun q hq =>
    hRR' (hmonoR q ((le_sup_left : T.faceMonoid ≤ _) hq))
  obtain ⟨Q0', hle, hfg, hsat, hw, hfree, hint, hunit, hmonoQ', hSsub⟩ :=
    monomial_mem_of_root_closed C R' hroot T.faceMonoid T.faceMonoid_fg T.weight_eq_zero_of_mem
      T.freeCoords T.faceMonoid_apply_freeCoords hQ0R' S hSf hSQ s0 (hSQ hs0S) hratio
  refine ⟨hdom, Q0', hle, hfg, hsat, hw, hfree, hint, hunit, ?_⟩
  
  obtain ⟨A0, d, W, hA0, hcA0, hchar, hfu⟩ := hS
  obtain ⟨a₀, ha₀, ha₀int⟩ := tpl_exists_interior hfg
  have hzwc : C.zeroWeightCone ⊆ ↑(Q0' ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))) :=
    fun x hx => sup_le_sup_right hle _ (T.zeroWeightCone_subset hx)
  have hB0 := chart_of_weight_kernel_face C hA0 hchar hfu Q0' T.freeCoords T.freeGenerator
    T.freeGenerator_spec hfg hsat hw hfree hzwc ha₀ ha₀int
  have hA0c : A0 ≤ C.center := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hcA0
  have hmonoF : ∀ q ∈ Q0' ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))),
      C.monomial q ∈ R' := by
    intro q hq
    have hq' : q ∈ AddSubmonoid.closure ((Q0' : Set (Fin C.dim → ℤ)) ∪ T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) := by
      rw [AddSubmonoid.closure_union, AddSubmonoid.closure_eq]
      exact hq
    refine monomial_mem_of_mem_closure C ?_ hq'
    rintro t (ht | ht)
    · exact hmonoQ' t ht
    · exact hRR' (hmonoR t ((le_sup_right : _ ≤ T.faceMonoid ⊔ _) (AddSubmonoid.subset_closure ht)))
  have hB0R' : Algebra.adjoin k (↑A0 ∪ C.monomial '' ↑(Q0' ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))))) ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRR' (hcenterR (hA0c hx))) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hmonoF q hq
  obtain ⟨R'', ⟨hR''B0, hdom''⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hR'loc hB0R'
  have hR''int : ∀ x : K, IsIntegral R'' x → x ∈ R'' := by
    obtain ⟨p'', hp'', rfl⟩ := id hR''B0
    exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hp'' hB0.2.2
  have hB0R'' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR''B0
  have hA0B0 : A0 ≤ Algebra.adjoin k (↑A0 ∪ C.monomial '' ↑(Q0' ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))))) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hcR'' : C.center ≤ R'' :=
    tpl_le_of_isLocalizationOf (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hcA0).2 (hA0B0.trans hB0R'')
      (hcenterR.trans hRR') hdom''
  have hBoldR'' : C.adjoinMonomials ↑(T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))) ≤ R'' := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hcR'' hx) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hB0R'' (Algebra.subset_adjoin (Set.mem_union_right _ ⟨q, sup_le_sup_right hle _ hq, rfl⟩))
  have hRR'' : R0 ≤ R'' :=
    tpl_le_of_isLocalizationOf (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hRspec).2 hBoldR'' hRR' hdom''
  have key : ∀ f ∈ Submodule.span R0 (C.monomial '' S), f / C.monomial s0 ∈ R'' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      rw [← monomial_sub]
      exact hB0R'' (Algebra.subset_adjoin (Set.mem_union_right _
        ⟨s - s0, (le_sup_left : Q0' ≤ _) (hSsub s hs), rfl⟩))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_div]
      exact R''.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact R''.mul_mem (hRR'' r.2) hx
  have hjm : j / C.monomial s0 ∈ R'' := key j (hJspan hjJ)
  have hjmu : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (j / C.monomial s0) := by
    refine isUnitIn_of_dominates hdom'' hjm ?_
    have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv hs0u
    rwa [inv_div] at this
  have hdivR'' : ∀ f ∈ J R0, f / j ∈ R'' := by
    intro f hf
    have hne := monomial_ne_zero C s0
    have : f / j = (f / C.monomial s0) * (j / C.monomial s0)⁻¹ := by
      field_simp
    rw [this]
    exact R''.mul_mem (key f (hJspan hf)) hjmu.2.2
  have hGR'' : Algebra.adjoin k (↑R0 ∪ (fun f => f / j) '' J R0) ≤ R'' := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRR'' hx) ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact hdivR'' f hf
  have hAR'' := normalization_le hGR'' hR''int
  have hR'specR'' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hR'A hAR'' hdom''.1
  have hR''loc := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR''B0).1
  have heq : R' = R'' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.eq_of_mem_spec_of_isUnitIn_iff hR'specR'' (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_self hR''loc)
    (fun a => ⟨fun h => isUnitIn_of_dominates hdom'' a.2 h, fun h => Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hdom''.1 h⟩)
  have hR'B0 := heq ▸ hR''B0
  refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hR'B0 ?_ ?_
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (fun x hx => hA0c hx))
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRR' (hcenterR hx)) ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact hmonoF q hq

end Desingularization.WeakFactorization.FreeFactorSplitting
