import Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.ParameterEvaluation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def coefficientIdeal (i : K →ₐ[k] L) (ν : L) (W : _root_.Desingularization.LogRegularModels.Model k L) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k L) (a : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => {g | ∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → ν ∈ R' → i g * ν ^ a ∈ J R'}

structure SideHypotheses (i : K →ₐ[k] L) (ν : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (W : _root_.Desingularization.LogRegularModels.Model k L) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k L) (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1) :
    Prop where
  base_axioms : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k
  grading_axioms : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k
  variety_axioms : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k
  ideal_axioms : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k
  isVariety_base : _root_.Desingularization.LogRegularModels.IsNormalVariety Y
  isVariety_total : _root_.Desingularization.LogRegularModels.IsNormalVariety W
  isIdeal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J
  invariant_ideal : G.IsInvariantIdeal W J
  homogeneous_iff : ∀ x, _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G x ↔ Desingularization.SemistableReduction.BallFamilies.IsMuHomogeneous i ν x
  transcendental : Transcendental i.fieldRange ν
  adjoin_eq_top : IntermediateField.adjoin k (Set.range i ∪ {ν}) = ⊤
  mem_of_mem_spec_over : ∀ R ∈ Y, ∀ R', R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinParameter i R ν) → BirationalCobordism.LiesOver i R' R → R' ∈ W

theorem spanIn_mono_subalgebra {A R : Subalgebra k K} (h : A ≤ R) (T : Set K) : _root_.Desingularization.LogRegularModels.spanIn A T ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  change x ∈ Submodule.span (↥A) T at hx
  change x ∈ Submodule.span (↥R) T
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have hs := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : ↥R) hx
    rw [Subalgebra.smul_def] at hs ⊢
    exact hs

theorem isUnitIn_coeff_of_isUnitIn_monomial {i : K →ₐ[k] L} {A R : Subalgebra k K} {Z : Subalgebra k L} {ν : L} (hAR : A ≤ R)
    (hov : BirationalCobordism.LiesOver i Z R) (hCZ : adjoinParameter i A ν ≤ Z) {c : K} (hcA : c ∈ A) {w : ℕ} (hU : _root_.Desingularization.LogRegularModels.IsUnitIn Z (i c * ν ^ w)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R c ∧ (w ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn Z ν) := by
  have hU' : i c * ν ^ w ∈ Z ∧ i c * ν ^ w ≠ 0 ∧ (i c * ν ^ w)⁻¹ ∈ Z := hU
  obtain ⟨_, hne, hinv⟩ := hU'
  have hcR : c ∈ R := hAR hcA
  have hicZ : i c ∈ Z := hCZ (map_mem_adjoinParameter i ν hcA)
  have hνZ : ν ∈ Z := hCZ (parameter_mem_adjoinParameter i A ν)
  have hc0 : i c ≠ 0 := left_ne_zero_of_mul hne
  have hpow : ν ^ w ≠ 0 := right_ne_zero_of_mul hne
  have hicU : _root_.Desingularization.LogRegularModels.IsUnitIn Z (i c) := by
    refine (show _ ∧ _ ∧ _ from ⟨hicZ, hc0, ?_⟩)
    have heq : (i c)⁻¹ = ν ^ w * (i c * ν ^ w)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hpow, mul_one]
    rw [heq]
    exact Z.mul_mem (Z.pow_mem hνZ w) hinv
  refine ⟨?_, fun hw => ?_⟩
  · by_contra hn
    have hmem : i c ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map i) :=
      (show _ ∧ _ from ⟨Subalgebra.mem_map.2 ⟨c, hcR, rfl⟩,
        fun hu => hn ((Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isUnit_map_iff i R c).1 hu)⟩)
    have hZmem := hov.2 hmem
    exact hZmem.2 hicU
  · have hinvU : _root_.Desingularization.LogRegularModels.IsUnitIn Z (i c)⁻¹ :=
      (show _ ∧ _ ∧ _ from ⟨hicU.2.2, inv_ne_zero hc0, by rw [inv_inv]; exact hicZ⟩)
    have hprod := isUnitIn_mul hinvU hU
    rw [inv_mul_cancel_left₀ hc0] at hprod
    exact isUnitIn_of_pow hνZ hw hprod

theorem map_le_of_over {i : K →ₐ[k] L} {R' : Subalgebra k L} {R : Subalgebra k K} (h : BirationalCobordism.LiesOver i R' R) :
    R.map i ≤ R' := by
  exact h.1

section
variable {i : K →ₐ[k] L} {ν : L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {W : _root_.Desingularization.LogRegularModels.Model k L} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k L} {G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1}

private theorem aux_le_of_mem_spec {M : Type u} [Field M] [Algebra k M] {A R : Subalgebra k M}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem spec_adjoinParameter_subset (h : SideHypotheses i ν Y W J G) {A : Subalgebra k K} (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) : _root_.Desingularization.LogRegularModels.spec (adjoinParameter i A ν) ⊆ W := by
  intro R' hR'
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := (h.base_axioms.spec_iff.1 hR').1
  have hBR' : adjoinParameter i A ν ≤ R' := aux_le_of_mem_spec hR'
  have hAS : A ≤ Subalgebra.comap i R' := fun a ha => hBR' (map_mem_adjoinParameter i ν ha)
  obtain ⟨R, ⟨hRA, hdom⟩, -⟩ := h.base_axioms.centre
    (Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isLocalSubalgebra_comap i hloc) hAS
  have hAR : A ≤ R := aux_le_of_mem_spec hRA
  have hmapR : R.map i ≤ R' := by
    rw [Subalgebra.map_le]; exact hdom.1
  have hov : BirationalCobordism.LiesOver i R' R := by
    refine (show _ ∧ _ from ⟨hmapR, ?_⟩)
    intro y hy
    have hy' : y ∈ R.map i ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (R.map i) y := hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy'.1
    have hxn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
      (show _ ∧ _ from ⟨hx, fun hu => hy'.2
        ((Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isUnit_map_iff i R x).2 hu)⟩)
    have hxS := hdom.2 hxn
    exact (show _ ∧ _ from ⟨hxS.1, fun hu => hxS.2
      ((Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isUnit_comap_iff i R' x).2 hu)⟩)
  have hsub : adjoinParameter i R ν ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hmapR hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hBR' (parameter_mem_adjoinParameter i A ν)
  exact h.mem_of_mem_spec_over R (hAY hRA) R' (h.base_axioms.mid hR' (adjoinParameter_mono i hAR ν) hsub) hov

theorem mem_spec_adjoinParameter (h : SideHypotheses i ν Y W J G) {A : Subalgebra k K} (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) {R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) {R' : Subalgebra k L} (hR'W : R' ∈ W) (hov : BirationalCobordism.LiesOver i R' R) (hν : ν ∈ R') :
    R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinParameter i A ν) := by
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
    obtain ⟨A', -, hA', -⟩ := h.variety_axioms.pt h.isVariety_total hR'W
    exact (h.base_axioms.spec_iff.1 hA').1
  have hAR : A ≤ R := aux_le_of_mem_spec hR
  have hmapR : R.map i ≤ R' := map_le_of_over hov
  have hB : adjoinParameter i A ν ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hmapR (Subalgebra.map_mono hAR hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact hν
  obtain ⟨Z, ⟨hZ, hdom⟩, -⟩ := h.base_axioms.centre hloc hB
  have hZW : Z ∈ W := spec_adjoinParameter_subset h hAY hZ
  have hdom' : _root_.Desingularization.LogRegularModels.Dominates R' (Z.map (AlgHom.id k L)) := by
    rw [Subalgebra.map_id]; exact hdom
  have hself : _root_.Desingularization.LogRegularModels.Dominates R' (R'.map (AlgHom.id k L)) := by
    rw [Subalgebra.map_id]; exact (show _ ∧ _ from ⟨le_rfl, subset_rfl⟩)
  have heq := Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.eq_of_dominates_map_of_dominates_map
    h.variety_axioms (AlgHom.id k L) h.isVariety_total hR'W hZW hloc hself hdom'
  rw [← heq]; exact hZ

private theorem coeff_mem_span {i : K →ₐ[k] L} {ν : L} (ht : Transcendental i.fieldRange ν) {A : Subalgebra k K}
    {T : Set L} (σ : L → K) (n : L → ℕ) (hT : ∀ s ∈ T, σ s ∈ A ∧ s = i (σ s) * ν ^ (n s))
    (q : Polynomial A) (g : K) (w : ℕ)
    (hmem : q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν * (i g * ν ^ w) ∈
      _root_.Desingularization.LogRegularModels.spanIn (adjoinParameter i A ν) T)
    (j : ℕ) : (q.coeff j : K) * g ∈
      _root_.Desingularization.LogRegularModels.spanIn A (σ '' {s | s ∈ T ∧ n s ≤ w + j}) := by
  have hmem' : _ ∈ Submodule.span (↥(adjoinParameter i A ν)) T := hmem
  obtain ⟨m, β, t, hsum⟩ := Submodule.mem_span_set'.1 hmem'
  have hpoly : ∀ r, ∃ p : Polynomial A, (β r : L) = p.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν := fun r =>
    exists_polynomial_of_mem_adjoinParameter i A ν (β r).2
  choose p hp using hpoly
  obtain ⟨N, hpN, hqN, hjN⟩ : ∃ N, (∀ r, (p r).natDegree < N) ∧ q.natDegree < N ∧ j < N := by
    refine ⟨(Finset.univ.sup fun r => (p r).natDegree) + q.natDegree + j + 1, fun r => ?_, by omega, by omega⟩
    have := Finset.le_sup (f := fun r => (p r).natDegree) (Finset.mem_univ r)
    omega
  let e : (Fin m × ℕ) ⊕ ℕ → K :=
    Sum.elim (fun x => ((p x.1).coeff x.2 : K) * σ (t x.1 : L)) (fun l => -((q.coeff l : K) * g))
  let d : (Fin m × ℕ) ⊕ ℕ → ℕ := Sum.elim (fun x => x.2 + n (t x.1 : L)) (fun l => l + w)
  have hL : ∑ x ∈ Finset.univ ×ˢ Finset.range N, i (e (Sum.inl x)) * ν ^ (d (Sum.inl x)) =
      q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν * (i g * ν ^ w) := by
    rw [Finset.sum_product, ← hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, hp r, Polynomial.eval₂_eq_sum_range' _ (hpN r), Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have htr := (hT (t r : L) (t r).2).2
    have hrw : ((i : K →+* L).comp A.val.toRingHom) ((p r).coeff l) * ν ^ l * (t r : L) =
        i ((p r).coeff l : K) * ν ^ l * (i (σ (t r : L)) * ν ^ n (t r : L)) := by
      rw [← htr]; rfl
    rw [hrw]
    show i (((p r).coeff l : K) * σ (t r : L)) * ν ^ (l + n (t r : L)) = _
    rw [map_mul, pow_add]; ring
  have hR : ∑ l ∈ Finset.range N, i (e (Sum.inr l)) * ν ^ (d (Sum.inr l)) =
      -(q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν * (i g * ν ^ w)) := by
    rw [Polynomial.eval₂_eq_sum_range' _ hqN, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    show i (-((q.coeff l : K) * g)) * ν ^ (l + w) = -(i (q.coeff l : K) * ν ^ l * (i g * ν ^ w))
    rw [map_neg, map_mul, pow_add]; ring
  have hid : i 0 * ν ^ ((w + j : ℕ) : ℤ) =
      ∑ b ∈ (Finset.univ ×ˢ Finset.range N).disjSum (Finset.range N), i (e b) * ν ^ (d b) := by
    rw [map_zero, zero_mul, Finset.sum_disjSum, hL, hR, add_neg_cancel]
  have hc := coeff_eq_sum_of_monomial_eq i ht _ d e ((w + j : ℕ) : ℤ) 0 hid
  rw [Finset.sum_filter, Finset.sum_disjSum] at hc
  have hr : ∑ l ∈ Finset.range N, (if ((d (Sum.inr l) : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) then e (Sum.inr l) else 0) =
      -((q.coeff j : K) * g) := by
    rw [Finset.sum_eq_single j]
    · show (if ((j + w : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) then -((q.coeff j : K) * g) else 0) = _
      rw [if_pos (by omega)]
    · intro l _ hl
      show (if ((l + w : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) then -((q.coeff l : K) * g) else 0) = 0
      rw [if_neg]; intro hc'; exact hl (by omega)
    · intro hj'; exact absurd (Finset.mem_range.2 hjN) hj'
  rw [hr] at hc
  have hq : (q.coeff j : K) * g = ∑ x ∈ Finset.univ ×ˢ Finset.range N,
      (if ((d (Sum.inl x) : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) then e (Sum.inl x) else 0) := by
    linear_combination hc
  rw [hq]
  show _ ∈ Submodule.span (↥A) _
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : ((d (Sum.inl x) : ℕ) : ℤ) = ((w + j : ℕ) : ℤ)
  · rw [if_pos hx]
    have hx' : ((x.2 + n (t x.1 : L) : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) := hx
    have hn : n (t x.1 : L) ≤ w + j := by omega
    have hgen : σ (t x.1 : L) ∈ Submodule.span (↥A) (σ '' {s | s ∈ T ∧ n s ≤ w + j}) :=
      Submodule.subset_span ⟨(t x.1 : L), ⟨(t x.1).2, hn⟩, rfl⟩
    have hsm := Submodule.smul_mem _ ((p x.1).coeff x.2) hgen
    rw [Subalgebra.smul_def] at hsm
    exact hsm
  · rw [if_neg hx]; exact Submodule.zero_mem _

theorem exists_generators_on_chart (h : SideHypotheses i ν Y W J G) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y) :
    ∃ (S : Set L) (σ : L → K) (n : L → ℕ), S.Finite ∧ (∀ s ∈ S, σ s ∈ A ∧ s = i (σ s) * ν ^ (n s)) ∧
      (∀ R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinParameter i A ν), J R' = _root_.Desingularization.LogRegularModels.spanIn R' S) ∧
      (∀ a, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, coefficientIdeal i ν W J a R = _root_.Desingularization.LogRegularModels.spanIn R (σ '' {s | s ∈ S ∧ n s ≤ a})) ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∀ g : K, (∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → _root_.Desingularization.LogRegularModels.IsUnitIn R' ν → i g ∈ J R') →
        g ∈ _root_.Desingularization.LogRegularModels.spanIn R (σ '' S) := by
  have hBchart : _root_.Desingularization.LogRegularModels.IsAffineChart (adjoinParameter i A ν) :=
    isChart_adjoinParameter i hA h.transcendental h.adjoin_eq_top
  have hBinv : G.IsInvariant (adjoinParameter i A ν) :=
    adjoinParameter_invariant h.grading_axioms i A ν G h.homogeneous_iff
  have hBW : _root_.Desingularization.LogRegularModels.spec (adjoinParameter i A ν) ⊆ W := spec_adjoinParameter_subset h hAY
  obtain ⟨S₀, hS₀B, hS₀hom, hS₀J⟩ := h.invariant_ideal _ hBchart hBinv hBW
  have hnoeth : IsNoetherianRing ↥(adjoinParameter i A ν) := (h.base_axioms.chart hBchart).1
  obtain ⟨T, hTS₀, hTfin, hTspan⟩ := h.base_axioms.fin_span hnoeth hS₀B
  have hJT : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinParameter i A ν),
      J R' = _root_.Desingularization.LogRegularModels.spanIn R' T := by
    intro R' hR'
    rw [hS₀J R' hR']
    have hBR' : adjoinParameter i A ν ≤ R' := aux_le_of_mem_spec hR'
    apply Set.Subset.antisymm
    · show (Submodule.span (↥R') S₀ : Set L) ⊆ Submodule.span (↥R') T
      refine Submodule.span_le.2 fun s hs => ?_
      have hsB : s ∈ _root_.Desingularization.LogRegularModels.spanIn (adjoinParameter i A ν) S₀ :=
        Submodule.subset_span hs
      rw [← hTspan] at hsB
      exact spanIn_mono_subalgebra hBR' T hsB
    · show (Submodule.span (↥R') T : Set L) ⊆ Submodule.span (↥R') S₀
      exact Submodule.span_mono hTS₀
  have hgen : ∀ s ∈ T, ∃ pr : K × ℕ, pr.1 ∈ A ∧ s = i pr.1 * ν ^ pr.2 := by
    intro s hs
    obtain ⟨l, hl⟩ := hS₀hom s (hTS₀ hs)
    have hhom : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G s :=
      (show ∃ l, s ∈ G.pc l from ⟨l, hl⟩)
    obtain ⟨w, c, hc⟩ := (h.homogeneous_iff s).1 hhom
    obtain ⟨hcA, hw⟩ := coeff_mem_of_monomial_mem_adjoinParameter i A h.transcendental (hS₀B (hTS₀ hs)) hc
    by_cases hc0 : c = 0
    · refine ⟨(0, 0), A.zero_mem, ?_⟩
      rw [hc, hc0]; simp
    · refine ⟨(c, w.toNat), hcA, ?_⟩
      rw [hc]
      show i c * ν ^ w = i c * ν ^ w.toNat
      rw [← zpow_natCast, Int.toNat_of_nonneg (hw hc0)]
  choose! pr hpr using hgen
  refine ⟨T, fun s => (pr s).1, fun s => (pr s).2, hTfin, hpr, hJT, ?_, ?_⟩
  · intro a R hR
    have hAR : A ≤ R := aux_le_of_mem_spec hR
    apply Set.Subset.antisymm
    · intro g hg
      have hg' : ∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → ν ∈ R' → i g * ν ^ a ∈ J R' := hg
      obtain ⟨Z, hZ, hov, hνZ, hiff⟩ := exists_point_over_of_mem_spec i h.transcendental hR (0 : A)
      have hZspec := h.base_axioms.spec_iff.1 hZ
      have hBZ : adjoinParameter i A ν ≤ Z := aux_le_of_mem_spec hZ
      have hmZ : i g * ν ^ a ∈ _root_.Desingularization.LogRegularModels.spanIn Z T := by
        rw [← hJT Z hZ]; exact hg' Z (hBW hZ) hov hνZ
      obtain ⟨b, hbB, hbU, hbm⟩ := (h.base_axioms.span_loc hZspec.2).1 hmZ
      obtain ⟨q, hq⟩ := exists_polynomial_of_mem_adjoinParameter i A ν hbB
      rw [hq] at hbm hbU
      have hkey := coeff_mem_span h.transcendental (fun s => (pr s).1) (fun s => (pr s).2) hpr q g a hbm 0
      have hνnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z ν := fun hu =>
        (hiff.1 hu).2.1 (by simp)
      have hevB : ∀ p : Polynomial A, p.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν ∈ adjoinParameter i A ν := by
        intro p
        rw [Polynomial.eval₂_eq_sum_range]
        exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (map_mem_adjoinParameter i ν (p.coeff l).2)
          (Subalgebra.pow_mem _ (parameter_mem_adjoinParameter i A ν) l)
      have hbsplit : q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν =
          ν * (q.divX.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν) + i (q.coeff 0 : K) := by
        conv_lhs => rw [← Polynomial.X_mul_divX_add q]
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
        rfl
      have hq0Z : _root_.Desingularization.LogRegularModels.IsUnitIn Z (i (q.coeff 0 : K)) := by
        by_contra hn
        have hcZ := hBZ (hevB q.divX)
        have hq0mem : i (q.coeff 0 : K) ∈ Z := hBZ (map_mem_adjoinParameter i ν (q.coeff 0).2)
        have h1 : ν * q.divX.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν ∈
            _root_.Desingularization.LogRegularModels.nonUnits Z :=
          (show _ ∧ _ from ⟨Z.mul_mem hνZ hcZ, fun hu => hνnu (isUnitIn_of_mul_left hνZ hcZ hu)⟩)
        have h2 : i (q.coeff 0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits Z :=
          (show _ ∧ _ from ⟨hq0mem, hn⟩)
        have hsum : q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν ∈
            _root_.Desingularization.LogRegularModels.nonUnits Z := by
          rw [← h.base_axioms.nonU_add hZspec.1, hbsplit]
          show _ ∈ Submodule.span (↥Z) _
          exact Submodule.add_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
        exact hsum.2 hbU
      have hq0R : _root_.Desingularization.LogRegularModels.IsUnitIn R (q.coeff 0 : K) := by
        by_contra hn
        have hmem : i (q.coeff 0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map i) :=
          (show _ ∧ _ from ⟨Subalgebra.mem_map.2 ⟨_, hAR (q.coeff 0).2, rfl⟩,
            fun hu => hn ((Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isUnit_map_iff i R _).1 hu)⟩)
        exact (hov.2 hmem).2 hq0Z
      have hRmem := spanIn_mono_subalgebra hAR _ hkey
      have hgeq : g = (q.coeff 0 : K)⁻¹ * ((q.coeff 0 : K) * g) := by
        rw [inv_mul_cancel_left₀ hq0R.2.1]
      rw [hgeq]
      have hinvR := Submodule.smul_mem (Submodule.span (↥R) ((fun s => (pr s).1) '' {s | s ∈ T ∧ (pr s).2 ≤ a + 0}))
        (⟨(q.coeff 0 : K)⁻¹, hq0R.2.2⟩ : ↥R) hRmem
      rw [Subalgebra.smul_def] at hinvR
      exact hinvR
    · intro g hg
      show ∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → ν ∈ R' → i g * ν ^ a ∈ J R'
      intro R' hR'W hov hν
      rw [hJT R' (mem_spec_adjoinParameter h hAY hR hR'W hov hν)]
      have hmapR : R.map i ≤ R' := map_le_of_over hov
      change g ∈ Submodule.span (↥R) _ at hg
      change i g * ν ^ a ∈ Submodule.span (↥R') T
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, ⟨hsT, hsa⟩, rfl⟩ := hx
        have hs := (hpr s hsT).2
        have hmem := Submodule.smul_mem (Submodule.span (↥R') T)
          (⟨ν ^ (a - (pr s).2), R'.pow_mem hν _⟩ : ↥R') (Submodule.subset_span hsT)
        rw [Subalgebra.smul_def, smul_eq_mul] at hmem
        convert hmem using 1
        have hst : ν ^ (a - (pr s).2) * s = ν ^ (a - (pr s).2) * (i (pr s).1 * ν ^ (pr s).2) := by
          rw [← hs]
        show i (pr s).1 * ν ^ a = ν ^ (a - (pr s).2) * s
        rw [hst, ← mul_assoc, mul_comm (ν ^ (a - (pr s).2)) (i (pr s).1), mul_assoc, ← pow_add,
          Nat.sub_add_cancel (show (pr s).2 ≤ a from hsa)]
      | zero => rw [map_zero, zero_mul]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
        have hsm := Submodule.smul_mem _ (⟨i r, hmapR (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)⟩ : ↥R') hx
        rw [Subalgebra.smul_def] at hsm
        exact hsm
  · intro R hR g hg
    have hAR : A ≤ R := aux_le_of_mem_spec hR
    obtain ⟨Z, hZ, hov, hνZ, hiff⟩ := exists_point_over_of_mem_spec i h.transcendental hR (1 : A)
    have hZspec := h.base_axioms.spec_iff.1 hZ
    have hBZ : adjoinParameter i A ν ≤ Z := aux_le_of_mem_spec hZ
    have hνU : _root_.Desingularization.LogRegularModels.IsUnitIn Z ν := by
      refine hiff.2 ?_
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> simp [R.one_mem]
    have hmZ : i g * ν ^ 0 ∈ _root_.Desingularization.LogRegularModels.spanIn Z T := by
      rw [pow_zero, mul_one, ← hJT Z hZ]; exact hg Z (hBW hZ) hov hνU
    obtain ⟨b, hbB, hbU, hbm⟩ := (h.base_axioms.span_loc hZspec.2).1 hmZ
    obtain ⟨q, hq⟩ := exists_polynomial_of_mem_adjoinParameter i A ν hbB
    rw [hq] at hbm hbU
    have hex : ∃ j, _root_.Desingularization.LogRegularModels.IsUnitIn R (q.coeff j : K) := by
      by_contra hn
      simp only [not_exists] at hn
      have hterm : ∀ j, i (q.coeff j : K) * ν ^ j ∈ _root_.Desingularization.LogRegularModels.nonUnits Z := by
        intro j
        have hmem : i (q.coeff j : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map i) :=
          (show _ ∧ _ from ⟨Subalgebra.mem_map.2 ⟨_, hAR (q.coeff j).2, rfl⟩,
            fun hu => hn j ((Desingularization.SemistableReduction.BallFamilies.CubePointLiesOverUniquePoint.isUnit_map_iff i R _).1 hu)⟩)
        have hjZ := hov.2 hmem
        have hpZ : ν ^ j ∈ Z := Z.pow_mem hνZ j
        exact (show _ ∧ _ from ⟨Z.mul_mem hjZ.1 hpZ, fun hu => hjZ.2 (isUnitIn_of_mul_left hjZ.1 hpZ hu)⟩)
      have hsum : q.eval₂ ((i : K →+* L).comp A.val.toRingHom) ν ∈
          _root_.Desingularization.LogRegularModels.nonUnits Z := by
        rw [← h.base_axioms.nonU_add hZspec.1, Polynomial.eval₂_eq_sum_range]
        show _ ∈ Submodule.span (↥Z) _
        exact Submodule.sum_mem _ fun j _ => Submodule.subset_span (hterm j)
      exact hsum.2 hbU
    obtain ⟨j, hj⟩ := hex
    have hkey := coeff_mem_span h.transcendental (fun s => (pr s).1) (fun s => (pr s).2) hpr q g 0 hbm j
    have hmono : (Submodule.span (↥A) ((fun s => (pr s).1) '' {s | s ∈ T ∧ (pr s).2 ≤ 0 + j}) : Set K) ⊆
        Submodule.span (↥A) ((fun s => (pr s).1) '' T) :=
      Submodule.span_mono (Set.image_mono fun s hs => hs.1)
    have hRmem := spanIn_mono_subalgebra hAR _ (hmono hkey)
    have hgeq : g = (q.coeff j : K)⁻¹ * ((q.coeff j : K) * g) := by
      rw [inv_mul_cancel_left₀ hj.2.1]
    rw [hgeq]
    have hinvR := Submodule.smul_mem (Submodule.span (↥R) ((fun s => (pr s).1) '' T))
      (⟨(q.coeff j : K)⁻¹, hj.2.2⟩ : ↥R) hRmem
    rw [Subalgebra.smul_def, smul_eq_mul] at hinvR
    exact hinvR

end
end Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
