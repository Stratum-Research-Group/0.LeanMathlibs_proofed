import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialMembership
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem pullback_mulIdeal_subset_self {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : SncSpace X π) (hperm : IsPermissibleCenter X π C) (R' : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R' ⊆ R' := by
  apply spanIn_subset
  rintro f ⟨R0, h0, hd, hf⟩
  have hπ0 : π R0 ⊆ R0 := fun a ha =>
    pullback_subset hX.is_variety hX.is_ideal R0 (Submodule.subset_span ⟨R0, h0, dominates_refl R0, ha⟩)
  have hC0 : C R0 ⊆ R0 := (hperm.1.2 R0 h0).1
  have hf0 : f ∈ (R0 : Set K) := by
    refine spanIn_subset R0 ?_ hf
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact R0.mul_mem (hπ0 ha) (hC0 hb)
  exact hd.1 hf0

private theorem coord_unit_mem_monomials {π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {X' : _root_.Desingularization.LogRegularModels.Model k K}
    (hX' : SncSpace X' π') {R' : Subalgebra k K} (hR' : R' ∈ X')
    (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' (π' R')) (hCd' : SncCoordinates Cd') (i' : Fin Cd'.r) :
    ((Cd'.e i' : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.monomials π' R' := by
  have h := logMonomial_mem_monomials hX' hR' Cd' hCd' (Pi.single i' 1)
  rw [logMonomial_eq_logLaurentMonomial] at h
  convert h using 1
  simp [logLaurentMonomial, Pi.single_apply]

theorem pullback_mulIdeal_eq_of_one_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hperm : IsPermissibleCenter X π C)
    {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ C R) : _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R = π R := by
  obtain ⟨hvar, -, hprin, -⟩ := hX
  obtain ⟨O, hOval, hO⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates
      (isLocal_of_mem hvar hR)
  have hsep : ∀ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R0 → R0 = R := fun R0 h0 hd =>
    hvar.2 R0 h0 R hR O hOval (dominates_trans hO hd) hO
  obtain ⟨g, hg⟩ := hprin R hR
  have hCR : C R ⊆ R := (hperm.1.2 R hR).1
  have hsub : ∀ f ∈ Desingularization.SemistableReduction.BallPresentations.mulIdeal π C R,
      f ∈ (Submodule.span R {g} : Set K) := by
    intro f hf
    simp only [mulIdeal, _root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf ⊢
    refine Submodule.span_le.mpr ?_ hf
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hg] at ha
    simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at ha
    have := Submodule.smul_mem _ (⟨b, hCR hb⟩ : R) ha
    simpa [Subalgebra.smul_def, mul_comm] using this
  have hg_mem : g ∈ Desingularization.SemistableReduction.BallPresentations.mulIdeal π C R := by
    simp only [mulIdeal, _root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    refine Submodule.subset_span ⟨g, ?_, 1, h1, (mul_one g).symm⟩
    rw [hg]
    exact Submodule.subset_span rfl
  rw [hg]
  simp only [_root_.Desingularization.LogRegularModels.pullback, _root_.Desingularization.LogRegularModels.spanIn]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R0, h0, hd, hf⟩
    obtain rfl := hsep R0 h0 hd
    exact hsub f hf
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨R, hR, dominates_refl R, hg_mem⟩

theorem blowup_chart_log_coordinates (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : SncSpace X π) (hperm : IsPermissibleCenter X π C) {R R' : Subalgebra k K} (hR : R ∈ X) (L : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R))
    (hL : SncCoordinates L) (hB : BoundaryCenter π C R) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    (∀ i, ((L.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) R') ∧
    ∃ L' : _root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R'), ∀ t, ∃ (v : K) (t' : Fin L'.c), _root_.Desingularization.LogRegularModels.IsUnitIn R' v ∧ L.y t = v * L'.y t' := by
  obtain ⟨i, i', hii', hC⟩ := hB L hL
  have hne : ((({i, i'} : Finset (Fin L.r)) : Set (Fin L.r))).Nonempty ∨ ((∅ : Finset (Fin L.c)) : Set (Fin L.c)).Nonempty :=
    Or.inl ⟨i, by simp⟩
  have hCR : C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun j => ((L.e j : Kˣ) : K)) ''
      (({i, i'} : Finset (Fin L.r)) : Set (Fin L.r)) ∪ L.y '' ((∅ : Finset (Fin L.c)) : Set (Fin L.c))) := by
    rw [hC]
    congr 1
    ext x
    simp [Set.image_insert_eq]
  obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, hCd', -, hζ, hg, hue, huy, he, hy, -, hfy, -⟩ :=
    hCC K X π C R R' L {i, i'} ∅ hX hperm hR hL hne hCR hR' hd
  have hX' := (hP K X π C hX hperm).1
  have hsub := pullback_mulIdeal_subset_self hX hperm R'
  have hunit : ∀ {v : K}, _root_.Desingularization.LogRegularModels.IsUnitIn R' v →
      v ∈ _root_.Desingularization.LogRegularModels.monomials
        (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) R' :=
    fun hv => mem_monomials_of_isUnitIn hsub hv
  have hone : _root_.Desingularization.LogRegularModels.IsUnitIn R' 1 := ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
  refine ⟨fun j => ?_, Cd', fun t => ?_⟩
  · rw [he j]
    refine mul_mem_monomials (mul_mem_monomials ?_ (hunit (hue j))) ?_
    · split_ifs
      · rw [hg]
        exact mul_mem_monomials (hunit hζ) (coord_unit_mem_monomials hX' hR' Cd' hCd' i₀)
      · exact hunit hone
    · rcases fe j with _ | j'
      · exact hunit hone
      · exact coord_unit_mem_monomials hX' hR' Cd' hCd' j'
  · have hyt := hy t
    have hnu : L.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [L.maxl]
      exact Submodule.subset_span (Or.inr ⟨t, rfl⟩)
    have hnu' := hd.2 hnu
    rcases hft : fy t with _ | (j' | t')
    · rw [hft] at hyt
      simp only [Finset.notMem_empty, if_false, one_mul, mul_one] at hyt
      exact absurd (hyt ▸ huy t) hnu'.2
    · exact absurd hft (hfy t j')
    · rw [hft] at hyt
      simp only [Finset.notMem_empty, if_false, one_mul] at hyt
      exact ⟨uy t, t', huy t, hyt⟩

private theorem mem_radical_singleton_iff {R' : Subalgebra k K} {m x : K} (hm : m ∈ R') :
    x ∈ _root_.Desingularization.LogRegularModels.radical R' {m} ↔
      ∃ hx : x ∈ R', (⟨x, hx⟩ : R') ∈ (Ideal.span {(⟨m, hm⟩ : R')}).radical := by
  simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn,
    Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hx, n, a, ha⟩
    refine ⟨hx, n, ?_⟩
    rw [Ideal.mem_span_singleton']
    exact ⟨a, Subtype.ext (by simpa [Subalgebra.smul_def] using ha)⟩
  · rintro ⟨hx, n, hn⟩
    rw [Ideal.mem_span_singleton'] at hn
    obtain ⟨a, ha⟩ := hn
    refine ⟨hx, n, a, ?_⟩
    have := congrArg Subtype.val ha
    simpa [Subalgebra.smul_def] using this

private theorem radical_singleton_add_mem {R' : Subalgebra k K} {m x y : K} (hm : m ∈ R')
    (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R' {m})
    (hy : y ∈ _root_.Desingularization.LogRegularModels.radical R' {m}) :
    x + y ∈ _root_.Desingularization.LogRegularModels.radical R' {m} := by
  obtain ⟨hxR, hx'⟩ := (mem_radical_singleton_iff hm).1 hx
  obtain ⟨hyR, hy'⟩ := (mem_radical_singleton_iff hm).1 hy
  exact (mem_radical_singleton_iff hm).2 ⟨R'.add_mem hxR hyR, Ideal.add_mem _ hx' hy'⟩

private theorem radical_singleton_mul_mem {R' : Subalgebra k K} {m c x : K} (hm : m ∈ R') (hc : c ∈ R')
    (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R' {m}) :
    c * x ∈ _root_.Desingularization.LogRegularModels.radical R' {m} := by
  obtain ⟨hxR, hx'⟩ := (mem_radical_singleton_iff hm).1 hx
  exact (mem_radical_singleton_iff hm).2 ⟨R'.mul_mem hc hxR, Ideal.mul_mem_left _ (⟨c, hc⟩ : R') hx'⟩

private theorem radical_singleton_zero_mem {R' : Subalgebra k K} {m : K} (hm : m ∈ R') :
    (0 : K) ∈ _root_.Desingularization.LogRegularModels.radical R' {m} :=
  (mem_radical_singleton_iff hm).2 ⟨R'.zero_mem, Ideal.zero_mem _⟩

theorem mem_monomials_pullback_of_permissible_blowup (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : SncSpace X π) (hperm : IsPermissibleCenter X π C) (hA : ∀ R ∈ X, (1 : K) ∉ C R → BoundaryCenter π C R)
    {R R' : Subalgebra k K} (hR : R ∈ X) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) {m : K}
    (hm : m ∈ _root_.Desingularization.LogRegularModels.monomials π R) : m ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) R' := by
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  have hmR' : m ∈ R' := hd.1 hmR
  refine ⟨hmR', hm0, ?_⟩
  obtain ⟨hloc', -⟩ := isLocal_and_dominates_of_mem_normalizedBlowup hR'
  obtain ⟨O, hOval, hO⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hloc'
  have hCR : C R ⊆ R := (hperm.1.2 R hR).1
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.pullback, _root_.Desingularization.LogRegularModels.spanIn,
    SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨R0, h0, hd0, hf0⟩ := hf
    have e : R0 = R := hX.is_variety.2 R0 h0 R hR O hOval (dominates_trans hO hd0) (dominates_trans hO hd)
    rw [e] at hf0
    simp only [mulIdeal, _root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf0
    induction hf0 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨haR, n, hn⟩ := hmrad ha
      have hbR : b ∈ R := hCR hb
      rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hn
      obtain ⟨c, hc⟩ := hn
      refine ⟨R'.mul_mem (hd.1 haR) (hd.1 hbR), n, ?_⟩
      rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨⟨(c : K) * b ^ n, hd.1 (R.mul_mem c.2 (R.pow_mem hbR n))⟩, ?_⟩
      rw [Subalgebra.smul_def] at hc ⊢
      simp only
      rw [mul_pow, ← hc]
      ring
    | zero => exact radical_singleton_zero_mem hmR'
    | add y z _ _ hy hz => exact radical_singleton_add_mem hmR' hy hz
    | smul r y _ hy =>
      rw [Subalgebra.smul_def]
      exact radical_singleton_mul_mem hmR' (hd.1 r.2) hy
  | zero => exact radical_singleton_zero_mem hmR'
  | add y z _ _ hy hz => exact radical_singleton_add_mem hmR' hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def]
    exact radical_singleton_mul_mem hmR' r.2 hy

private theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R T ⊆ _root_.Desingularization.LogRegularModels.spanIn R' T := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have := Submodule.smul_mem _ (⟨r, h r.2⟩ : R') hy
    simpa [Subalgebra.smul_def] using this

private theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R T) =
      _root_.Desingularization.LogRegularModels.spanIn R' T := by
  apply Set.Subset.antisymm
  · simp only [_root_.Desingularization.LogRegularModels.spanIn]
    exact Submodule.span_le.mpr (spanIn_subset_spanIn_of_le h T)
  · simp only [_root_.Desingularization.LogRegularModels.spanIn]
    exact Submodule.span_mono Submodule.subset_span

theorem monomialHull_pullback_eq_span (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : SncSpace X π) (hperm : IsPermissibleCenter X π C) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hLM : IsLogMonomial π II X)
    (hA : ∀ R ∈ X, (1 : K) ∉ C R → BoundaryCenter π C R) {R R' : Subalgebra k K} (hR : R ∈ X)
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomialHull π II R) := by
  obtain ⟨P⟩ := hLM R hR
  have hhull := monomialHull_eq_span_presentation K X π II R P hX hR
  have hX' := (hP K X π C hX hperm).1
  obtain ⟨hloc', -⟩ := isLocal_and_dominates_of_mem_normalizedBlowup hR'
  obtain ⟨O, hOval, hO⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hloc'
  have hsepR : ∀ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R0 → R0 = R := fun R0 h0 hd0 =>
    hX.is_variety.2 R0 h0 R hR O hOval (dominates_trans hO hd0) (dominates_trans hO hd)
  have hJ : _root_.Desingularization.LogRegularModels.pullback X II R' =
      _root_.Desingularization.LogRegularModels.spanIn R' (II R) := by
    simp only [_root_.Desingularization.LogRegularModels.pullback, _root_.Desingularization.LogRegularModels.spanIn]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨R0, h0, hd0, hf⟩
      rw [hsepR R0 h0 hd0] at hf
      exact Submodule.subset_span hf
    · rw [Submodule.span_le]
      intro f hf
      exact Submodule.subset_span ⟨R, hR, hd, hf⟩
  have hmonoR : ∀ a, _root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates a ∈
      _root_.Desingularization.LogRegularModels.monomials π R := fun a =>
    logMonomial_mem_monomials hX hR P.coordinates P.snc a
  have hmono' : ∀ a, _root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates a ∈
      _root_.Desingularization.LogRegularModels.monomials
        (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) R' :=
    fun a => mem_monomials_pullback_of_permissible_blowup hP hCC hX hperm hA hR hR' hd (hmonoR a)
  have hyR : ∀ t, P.coordinates.y t ∈ R := by
    intro t
    have hnu : P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [P.coordinates.maxl]
      exact Submodule.subset_span (Or.inr ⟨t, rfl⟩)
    exact hnu.1
  have hIIsub : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R'
      (_root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j)) := by
    rw [P.presentation_eq]
    refine (spanIn_subset_spanIn_of_le hd.1 _).trans ?_
    simp only [_root_.Desingularization.LogRegularModels.spanIn]
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ (⟨a, ha, rfl⟩ | hb)
    · exact Submodule.subset_span ⟨a, Or.inl ha, rfl⟩
    · obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.1 hb
      have hmem : _root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates a ∈
          Submodule.span R' (_root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates ''
            (P.initialSize ∪ ⋃ j, P.size j)) :=
        Submodule.subset_span ⟨a, Or.inr (Set.mem_iUnion.2 ⟨j, ha⟩), rfl⟩
      have := Submodule.smul_mem _ (⟨P.coordinates.y (P.unit j), hd.1 (hyR _)⟩ : R') hmem
      simpa [Subalgebra.smul_def, mul_comm] using this
  rw [hhull, spanIn_spanIn_of_le hd.1]
  apply Set.Subset.antisymm
  · unfold monomialHull
    apply Set.biInter_subset_of_mem
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact hmono' a
    · rw [hJ]
      simp only [_root_.Desingularization.LogRegularModels.spanIn] at hIIsub ⊢
      exact Submodule.span_le.mpr hIIsub
  · unfold monomialHull
    apply Set.subset_iInter₂
    rintro S ⟨hS, hJS⟩
    rw [hJ] at hJS
    have hIIS : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S :=
      (Submodule.subset_span : II R ⊆ (Submodule.span R' (II R) : Set K)).trans hJS
    simp only [_root_.Desingularization.LogRegularModels.spanIn]
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with ha | ha
    · apply hIIS
      rw [P.presentation_eq]
      exact Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ha
      have hprod : _root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates a *
          P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.spanIn R' S := by
        apply hIIS
        rw [P.presentation_eq]
        exact Submodule.subset_span (Or.inr (Set.mem_iUnion.2 ⟨j, a, hj, rfl⟩))
      by_cases h1 : (1 : K) ∈ C R
      · have e : R' = R := ((hP K X π C hX hperm).2 R hR h1).2 R' hR' hd
        subst e
        have hπeq := pullback_mulIdeal_eq_of_one_mem hX hperm hR h1
        have hS' : S ⊆ _root_.Desingularization.LogRegularModels.monomials π R' := by
          rw [← monomials_congr hπeq]
          exact hS
        obtain ⟨s, -, -, haff, hXs⟩ := hX.is_variety.1
        have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' := by
          rw [hXs] at hR
          obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR
          exact ⟨A, haff A hAs, hRA⟩
        exact mem_span_of_mul_free_coordinate_mem_span hpt hloc' P.coordinates hS' (hmonoR a) (P.unit j) hprod
      · obtain ⟨-, L', hL'⟩ := blowup_chart_log_coordinates hP hCC hX hperm hR P.coordinates P.snc (hA R hR h1) hR' hd
        obtain ⟨v, t', hv, hyv⟩ := hL' (P.unit j)
        rw [hyv, ← mul_assoc] at hprod
        have hm' := mul_mem_monomials (hmono' a) (mem_monomials_of_isUnitIn (pullback_mulIdeal_subset_self hX hperm R') hv)
        obtain ⟨s, -, -, haff, hXs⟩ := hX'.is_variety.1
        have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' := by
          rw [hXs] at hR'
          obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
          exact ⟨A, haff A hAs, hRA⟩
        have hmv := mem_span_of_mul_free_coordinate_mem_span hpt hloc' L' hS hm' t' hprod
        simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hmv
        have key : ((⟨v⁻¹, hv.2.2⟩ : R') •
            (_root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates a * v) : K) =
            _root_.Desingularization.WeakFactorization.MonomialTowers.monomial P.coordinates a := by
          rw [Subalgebra.smul_def]
          show v⁻¹ * (_ * v) = _
          rw [mul_comm _ v, ← mul_assoc, inv_mul_cancel₀ hv.2.1, one_mul]
        rw [SetLike.mem_coe, ← key]
        exact Submodule.smul_mem _ _ hmv

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
