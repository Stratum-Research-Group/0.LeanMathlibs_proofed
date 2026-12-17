import Desingularization.WeakFactorization.FreeFactorSplitting.ToricPointLift
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupPointMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.FreeFactorSplitting Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood

universe u

private theorem spanIn_mem_iff_ideal_span {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) {s : Set K} (hs : s ⊆ A) (x : A) :
    (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn A s ↔ x ∈ Ideal.span {y : A | (y : K) ∈ s} := by
  let f : A →ₗ[A] K := Algebra.linearMap A K
  have hf : ∀ y : A, f y = (y : K) := fun _ => rfl
  have himg : f '' {y : A | (y : K) ∈ s} = s := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      exact ⟨⟨z, hs hz⟩, hz, rfl⟩
  have hsp : (Submodule.span A s : Submodule A K) =
      Submodule.map f (Submodule.span A {y : A | (y : K) ∈ s}) := by
    rw [Submodule.map_span, himg]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [hsp, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext (by rw [← hf y, hyx])
    subst this
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩

private theorem spanIn_subset_of_le {k K : Type u} [Field k] [Field K] [Algebra k K]
    {A B : Subalgebra k K} (h : A ≤ B) (s : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn A s ⊆ _root_.Desingularization.LogRegularModels.spanIn B s := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : B) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

private theorem radical_eq_of_pow_mem {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) {X Y : Set K} (hX : X ⊆ A) (hY : Y ⊆ A)
    (hXY : ∀ x ∈ X, ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn A Y)
    (hYX : ∀ y ∈ Y, ∃ n : ℕ, y ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn A X) :
    _root_.Desingularization.LogRegularModels.radical A X = _root_.Desingularization.LogRegularModels.radical A Y := by
  have key : ∀ {X Y : Set K}, X ⊆ A → Y ⊆ A →
      (∀ x ∈ X, ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn A Y) →
      _root_.Desingularization.LogRegularModels.radical A X ⊆ _root_.Desingularization.LogRegularModels.radical A Y := by
    intro X Y hX hY hXY f hfX
    obtain ⟨hfA, n, hn⟩ := hfX
    have hle : Ideal.span {y : A | (y : K) ∈ X} ≤ (Ideal.span {y : A | (y : K) ∈ Y}).radical := by
      rw [Ideal.span_le]
      intro a ha
      obtain ⟨m, hm⟩ := hXY a ha
      refine ⟨m, (spanIn_mem_iff_ideal_span A hY (a ^ m)).mp ?_⟩
      simpa using hm
    have hrad := Ideal.radical_le_radical_iff.mpr hle
    have hfI : (⟨f, hfA⟩ : A) ∈ (Ideal.span {y : A | (y : K) ∈ X}).radical :=
      ⟨n, (spanIn_mem_iff_ideal_span A hX _).mp (by simpa using hn)⟩
    obtain ⟨m, hm⟩ := hrad hfI
    refine ⟨hfA, m, ?_⟩
    have := (spanIn_mem_iff_ideal_span A hY _).mpr hm
    simpa using this
  exact Set.Subset.antisymm (key hX hY hXY) (key hY hX hYX)

theorem exists_toricPoint_of_mem_normalized_blowup : ToricPointLiftsToBlowup.{u} := by
  intro k K _ _ _ _ C R D J T R' hsm hDR hS hR'
  obtain ⟨S, hSf, _, hSQ, hJ⟩ := hS
  obtain ⟨hdom, Q0', hle, hfg, hsat, hw, hfree, hcof, hneg, hmem⟩ :=
    toric_point_lift_spec C T hsm hSf hSQ hJ hR'
  have hmonoR : ∀ q ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))),
      C.monomial q ∈ R := by
    intro q hq
    obtain ⟨p, -, hRp⟩ := T.mem_spec
    rw [hRp]
    exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)))
  have hunit : ∀ {f : K}, _root_.Desingularization.LogRegularModels.IsUnitIn R f →
      _root_.Desingularization.LogRegularModels.IsUnitIn R' f :=
    fun ⟨h1, h2, h3⟩ => ⟨hdom.1 h1, h2, hdom.1 h3⟩
  have hrad : ∃ a₀ ∈ Q0', (∀ a ∈ Q0', ∃ N : ℕ, N • a₀ - a ∈ Q0') ∧
      _root_.Desingularization.LogRegularModels.radical R'
          ((_root_.Desingularization.LogRegularModels.pullback {R} D) R') =
        _root_.Desingularization.LogRegularModels.radical R' {C.monomial a₀} := by
    obtain ⟨a₀, ha₀, hcofT, hradT⟩ := T.boundary_radical
    refine ⟨a₀, hle ha₀, hcof a₀ ha₀ hcofT, ?_⟩
    have hpb : (_root_.Desingularization.LogRegularModels.pullback {R} D) R' =
        _root_.Desingularization.LogRegularModels.spanIn R' (D R) := by
      simp only [_root_.Desingularization.LogRegularModels.pullback, Set.mem_singleton_iff, exists_eq_left,
        hdom, true_and, Set.ofPred_mem_eq]
    have hss : _root_.Desingularization.LogRegularModels.radical R'
        (_root_.Desingularization.LogRegularModels.spanIn R' (D R)) =
        _root_.Desingularization.LogRegularModels.radical R' (D R) := by
      simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn,
        Submodule.span_span]
    have ha₀R : C.monomial a₀ ∈ R := hmonoR a₀ ((le_sup_left : T.faceMonoid ≤ _) ha₀)
    rw [hpb, hss]
    refine radical_eq_of_pow_mem R' (fun x hx => hdom.1 (hDR hx))
      (Set.singleton_subset_iff.mpr (hdom.1 ha₀R)) ?_ ?_
    · intro x hx
      have hxr : x ∈ _root_.Desingularization.LogRegularModels.radical R (D R) :=
        ⟨hDR hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩
      rw [hradT] at hxr
      obtain ⟨-, n, hn⟩ := hxr
      exact ⟨n, spanIn_subset_of_le hdom.1 _ hn⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      have hyr : C.monomial a₀ ∈ _root_.Desingularization.LogRegularModels.radical R {C.monomial a₀} :=
        ⟨ha₀R, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
      rw [← hradT] at hyr
      obtain ⟨-, n, hn⟩ := hyr
      exact ⟨n, spanIn_subset_of_le hdom.1 _ hn⟩
  refine ⟨{ faceMonoid := Q0'
            freeCoords := T.freeCoords
            freeGenerator := T.freeGenerator
            faceMonoid_fg := hfg
            faceMonoid_saturated := hsat
            weight_eq_zero_of_mem := hw
            zeroWeightCone_subset := fun x hx => (sup_le_sup_right hle _) (T.zeroWeightCone_subset hx)
            freeCoords_range := T.freeCoords_range
            freeGenerator_spec := T.freeGenerator_spec
            faceMonoid_apply_freeCoords := hfree
            mem_spec := hmem
            not_isUnitIn_freeGenerator := fun j hj hU =>
              T.not_isUnitIn_freeGenerator j hj
                (isUnitIn_of_dominates hdom
                  (hmonoR _ ((le_sup_right : AddSubmonoid.closure _ ≤ T.faceMonoid ⊔ _)
                    (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩))) hU)
            neg_mem_of_isUnitIn := hneg
            boundary_radical := hrad
            valuation_condition := fun ν h0 hu hg =>
              T.valuation_condition ν (fun q hq => h0 q (hle hq)) (fun q hq hU => hu q (hle hq) (hunit hU)) hg },
    fun _ h => h, fun _ hj => ⟨hj, rfl⟩, hle⟩

end Desingularization.WeakFactorization
