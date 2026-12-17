import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.WallCharts.BaseFieldCase
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def maximalIdealSq (R : Subalgebra k K) : Submodule R K :=
  Submodule.span R {p | ∃ a ∈ _root_.Desingularization.LogRegularModels.nonUnits R, ∃ b ∈ _root_.Desingularization.LogRegularModels.nonUnits R, p = a * b}

open Desingularization.SemistableReduction.BirationalAlgebra in
private theorem dim_ge [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hpt : IsPoint R) {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) :
    ((C.r + C.c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
  classical
  have hb := base_field_axioms k
  obtain ⟨A, hA, hRA⟩ := hpt
  have hAR : A ≤ R := (hb.spec_iff.mp hRA).2.1
  have hWR : ∀ i, C.W i ∈ R := by
    intro i
    have := (C.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
    simpa using this
  set A' : Subalgebra k K := A ⊔ Algebra.adjoin k (Set.range C.W) with hA'def
  have hWA' : ∀ i, C.W i ∈ A' := fun i =>
    (le_sup_right : Algebra.adjoin k (Set.range C.W) ≤ A') (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hA'R : A' ≤ R := sup_le hAR (Algebra.adjoin_le (Set.range_subset_iff.mpr hWR))
  have hRA' : R ∈ _root_.Desingularization.LogRegularModels.spec A' := hb.mid hRA le_sup_left hA'R
  obtain ⟨p, hp, hpU, -, hloc⟩ := hb.atPrime hA'R hRA'
  have hfg : A'.FG := hA.1.sup ⟨Finset.univ.image C.W, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  haveI : Algebra.FiniteType k A' := (Subalgebra.fg_iff_finiteType _).mp hfg
  have halg : Algebra.IsAlgebraic A' K := by
    constructor
    intro x
    obtain ⟨a, ha, b, hb0, hbne, rfl⟩ := hA.2.1 x
    have ha' : a ∈ A' := (le_sup_left : A ≤ A') ha
    have hb' : b ∈ A' := (le_sup_left : A ≤ A') hb0
    refine ⟨Polynomial.C (⟨b, hb'⟩ : A') * Polynomial.X - Polynomial.C ⟨a, ha'⟩, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.coeff · 1) h
      simp at this
      exact hbne (by simpa using congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show b * (a / b) - a = 0
      rw [mul_div_cancel₀ _ hbne, sub_self]
  haveI : FaithfulSMul k A' := (faithfulSMul_iff_algebraMap_injective k A').mpr (algebraMap k A').injective
  haveI : FaithfulSMul A' K := (faithfulSMul_iff_algebraMap_injective A' K).mpr Subtype.val_injective
  have htrA : Algebra.trdeg k A' = Algebra.trdeg k K := by
    have h1 := trdeg_add_eq k A' (A := K)
    rw [trdeg_eq_zero (R := A') (A := K), add_zero] at h1
    exact h1
  have htrF : Algebra.trdeg k (FractionRing A') = ((C.r + C.c + C.d : ℕ) : Cardinal) := by
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, htrA, C.dim]
  obtain ⟨h, d', hh, hd', hsum⟩ := LogCharts.dimensionFormula k A' (C.r + C.c + C.d) htrF p hp
  haveI := hp
  have hd'le : d' ≤ C.d :=
    LogCharts.EtaleLogCharts.trdeg_fractionRing_quotient_le_of_residueBasis C.res hA'R hWA' p hpU hd'
  have hdim : ringKrullDim R = (p.height : WithBot ℕ∞) :=
    @IsLocalization.AtPrime.ringKrullDim_eq_height A' _ p hp R _ (Subalgebra.inclusion hA'R).toRingHom.toAlgebra hloc
  rw [hdim, hh]
  exact_mod_cast (by omega : C.r + C.c ≤ h)

private theorem mem_span_iff {R : Subalgebra k K} (T : Set R) (x : R) :
    (x : K) ∈ Submodule.span R ((fun y : R => (y : K)) '' T) ↔ x ∈ Ideal.span T := by
  have hT : (fun y : R => (y : K)) '' T = (Algebra.linearMap R K) '' T := rfl
  rw [hT, Submodule.span_image]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := Subtype.val_injective hxy
    subst this
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩

private theorem e_mem {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ j, 0 ≤ a j) (i : Fin C.r) : (C.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  classical
  rw [C.maxl]
  refine Submodule.subset_span (Set.mem_union_left _ ⟨Pi.single i 1, (hQ _).2 (fun j => ?_), ?_, ?_⟩)
  · by_cases h : j = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · intro h
    have := congrFun h i
    simp at this
  · rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
      Pi.single_eq_same, zpow_one]

theorem mem_nonunits_of_mem_span (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {S : Set K} (hS : S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  have h := hb.nonU_add hR
  rw [← h]
  exact Submodule.span_mono hS hx

theorem zero_mem_nonunits (R : Subalgebra k K) : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩

theorem coordinate_not_mem_maximalIdealSq [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ j, 0 ≤ a j) (l : Fin (C.r + C.c)) :
    Fin.append (fun i => (C.e i : K)) C.y l ∉ maximalIdealSq R := by
  classical
  have hb := base_field_axioms k
  obtain ⟨hloc, -, -, hnoeth, -⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt
  haveI : IsLocalRing R := hb.loc_iff.mp hloc
  haveI : IsNoetherianRing R := hnoeth
  intro hmem
  set g : Fin (C.r + C.c) → K := Fin.append (fun i => (C.e i : K)) C.y with hg
  have hgR : ∀ i, g i ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [hg, Fin.append_left]
      exact e_mem C hQ i
    · rw [hg, Fin.append_right, C.maxl]
      exact Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
  set v : Fin (C.r + C.c) → R := fun i => ⟨g i, (hgR i).1⟩ with hv
  have hmv : ∀ x : R, x ∈ IsLocalRing.maximalIdeal R ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h
      exact ⟨x.2, fun hu => h ((hb.isU_iff x).mp hu)⟩
    · intro h hu
      exact h.2 ((hb.isU_iff x).mpr hu)
  have hsub : {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y ⊆
      (Submodule.span R ((fun y : R => (y : K)) '' Set.range v) : Set K) := by
    rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
      have hai : 0 ≤ a i := (hQ a).1 ha i
      have hpos : 1 ≤ a i := by
        have : a i ≠ 0 := hi
        omega
      set b : Fin C.r → ℤ := a - Pi.single i 1 with hbdef
      have hbQ : b ∈ C.Q := by
        refine (hQ b).2 (fun j => ?_)
        by_cases h : j = i
        · subst h
          simp [hbdef]
          omega
        · simp [hbdef, Pi.single_eq_of_ne h]
          exact (hQ a).1 ha j
      have hab : a = b + Pi.single i 1 := by
        simp [hbdef]
      have hprod : ((∏ j, C.e j ^ a j : Kˣ) : K) = ((∏ j, C.e j ^ b j : Kˣ) : K) * (C.e i : K) := by
        have hs : (∏ j, C.e j ^ ((Pi.single i (1 : ℤ) : Fin C.r → ℤ) j)) = C.e i := by
          rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
            Pi.single_eq_same, zpow_one]
        rw [hab]
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, hs, Units.val_mul]
      have hcR := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SeparatingBases.prod_zpow_mem_of_mem_monoid C hbQ
      rw [hprod]
      have hei : (C.e i : K) ∈ Submodule.span R ((fun y : R => (y : K)) '' Set.range v) := by
        refine Submodule.subset_span ⟨v (Fin.castAdd C.c i), ⟨_, rfl⟩, ?_⟩
        simp [hv, hg, Fin.append_left]
      have := Submodule.smul_mem _ (⟨_, hcR⟩ : R) hei
      rwa [Subalgebra.smul_def] at this
    · refine Submodule.subset_span ⟨v (Fin.natAdd C.r j), ⟨_, rfl⟩, ?_⟩
      simp [hv, hg, Fin.append_right]
  have hspan : IsLocalRing.maximalIdeal R = Ideal.span (Set.range v) := by
    apply le_antisymm
    · intro x hx
      have hxK := (hmv x).1 hx
      rw [C.maxl] at hxK
      have : (x : K) ∈ Submodule.span R ((fun y : R => (y : K)) '' Set.range v) :=
        Submodule.span_le.mpr hsub hxK
      exact (mem_span_iff _ x).1 this
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hmv _).2 (hgR i)
  have hsq : v l ∈ IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R := by
    have hsubset : {p | ∃ a ∈ _root_.Desingularization.LogRegularModels.nonUnits R,
        ∃ b ∈ _root_.Desingularization.LogRegularModels.nonUnits R, p = a * b} ⊆
        (fun y : R => (y : K)) '' ((IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R : Submodule R R) : Set R) := by
      rintro _ ⟨a, ha, b, hb', rfl⟩
      exact ⟨(⟨a, ha.1⟩ : R) • (⟨b, hb'.1⟩ : R), Submodule.smul_mem_smul ((hmv _).2 ha) ((hmv _).2 hb'), rfl⟩
    have : ((v l : R) : K) ∈ Submodule.span R
        ((fun y : R => (y : K)) '' ((IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R : Submodule R R) : Set R)) :=
      Submodule.span_mono hsubset hmem
    rw [mem_span_iff] at this
    simpa [Ideal.span, Submodule.span_eq] using this
  set N : Ideal R := Ideal.span (((Finset.univ.erase l).image v : Finset R) : Set R) with hN
  have hle : IsLocalRing.maximalIdeal R ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
      (IsNoetherian.noetherian _) (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    conv_lhs => rw [hspan]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hil : i = l
    · subst hil
      exact Submodule.mem_sup_right hsq
    · refine Submodule.mem_sup_left (Ideal.subset_span ?_)
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨i, hil, rfl⟩
  have hNm : N = IsLocalRing.maximalIdeal R := by
    refine le_antisymm ?_ hle
    rw [hN, Ideal.span_le]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (hmv _).2 (hgR i)
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [← hNm] at h1
  have h2 : Submodule.spanFinrank N ≤ C.r + C.c - 1 := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 := dim_ge hpt C
  have hpos : 0 < C.r + C.c := l.pos
  have h4 : ((C.r + C.c : ℕ) : WithBot ℕ∞) ≤ ((C.r + C.c - 1 : ℕ) : WithBot ℕ∞) :=
    h3.trans (h1.trans (by exact_mod_cast h2))
  have h5 : C.r + C.c ≤ C.r + C.c - 1 := by exact_mod_cast h4
  omega

theorem log_coordinate_mem_nonunits {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ j, 0 ≤ a j) (i : Fin C.r) : (C.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  exact e_mem C hQ i

theorem log_coordinate_not_mem_maximalIdealSq [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ j, 0 ≤ a j) (i : Fin C.r) : (C.e i : K) ∉ maximalIdealSq R := by
  simpa [Fin.append_left] using coordinate_not_mem_maximalIdealSq hpt C hQ (Fin.castAdd C.c i)

theorem regular_coordinate_not_mem_maximalIdealSq [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ j, 0 ≤ a j) (j : Fin C.c) : C.y j ∉ maximalIdealSq R := by
  simpa [Fin.append_right] using coordinate_not_mem_maximalIdealSq hpt C hQ (Fin.natAdd C.r j)

end Desingularization.WeakFactorization.WallCharts
