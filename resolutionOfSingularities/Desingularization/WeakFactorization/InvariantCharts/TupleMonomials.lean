import Desingularization.WeakFactorization.InvariantCharts.CoefficientPowers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem idealsAtZero_mono (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R} (hR : R ∈ Y) {a b : ℕ} (h : a ≤ b) :
    J0 a R ⊆ J0 b R := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (hH.monomial_at_zero _ R hR)

theorem idealsAtInfinity_mono (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R} (hR : R ∈ Y) {a b : ℕ} (h : a ≤ b) :
    Jinf a R ⊆ Jinf b R := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (hH.monomial_at_infinity _ R hR)

theorem weightIdeal_eq_of_mem (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R} (hR : R ∈ Y) {c : ℕ} (hc : c ≤ a₀ + b₀ + 1) :
    (c ≤ a₀ → interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = J0 c R) ∧
    (a₀ < c → interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = Jinf (a₀ + b₀ + 1 - c) R) := by
  refine ⟨fun hca => ?_, fun hca => ?_⟩
  · show J0 c R ∩ Jinf (a₀ + b₀ + 1 - c) R = J0 c R
    rw [hH.generates_at_infinity _ (by omega) R hR, ← hH.same_field R hR]
    exact Set.inter_eq_left.mpr (idealsAtZero_mono hH hR hca)
  · show J0 c R ∩ Jinf (a₀ + b₀ + 1 - c) R = Jinf (a₀ + b₀ + 1 - c) R
    rw [hH.generates_at_zero c hca.le R hR, hH.same_field R hR]
    exact Set.inter_eq_right.mpr (idealsAtInfinity_mono hH hR (by omega))

theorem exists_finite_generators_weightIdeal (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y)
    {c : ℕ} (hc : c ≤ a₀ + b₀ + 1) : ∃ S : Set K, S.Finite ∧ S ⊆ sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧
      (∀ x ∈ S, x ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  
  obtain ⟨J, hJ, hJeq⟩ : ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K,
      _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J ∧
      ∀ R ∈ Y, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = J R := by
    by_cases hca : c ≤ a₀
    · exact ⟨J0 c, hH.ideal_at_zero c, fun R hR => (weightIdeal_eq_of_mem hH hR hc).1 hca⟩
    · exact ⟨Jinf (a₀ + b₀ + 1 - c), hH.ideal_at_infinity _,
        fun R hR => (weightIdeal_eq_of_mem hH hR hc).2 (lt_of_not_ge hca)⟩
  obtain ⟨S, hSfin, hSV, -, hSspan⟩ := hJ V hV hVY
  have hspan : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V,
      interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R =
        _root_.Desingularization.LogRegularModels.spanIn R (S \ {0}) := by
    intro R hR
    rw [hJeq R (hVY hR), hSspan R hR]
    simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_sdiff_singleton_zero]
  refine ⟨S \ {0}, hSfin.sdiff, fun x hx => ⟨hSV hx.1, fun R hR => ?_⟩, fun x hx => hx.2, hspan⟩
  rw [hspan R hR]
  exact Submodule.subset_span hx

theorem exists_finite_chart_cover_with_generators (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) : ∃ (s : Set (Subalgebra k K))
    (S : Subalgebra k K → ℕ → Set K), s.Finite ∧ (∀ V ∈ s, Desingularization.LogRegularModels.IsAffineChart V ∧ _root_.Desingularization.LogRegularModels.spec V ⊆ Y) ∧ Y = ⋃ V ∈ s, _root_.Desingularization.LogRegularModels.spec V ∧
    ∀ V ∈ s, ∀ c ≤ a₀ + b₀ + 1, (S V c).Finite ∧ S V c ⊆ sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧
      (∀ x ∈ S V c, x ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R (S V c) := by
  obtain ⟨⟨s, hsfin, -, hsA, hYs⟩, -⟩ := hH.is_variety
  have hsY : ∀ V ∈ s, _root_.Desingularization.LogRegularModels.spec V ⊆ Y := fun V hV => by
    rw [hYs]; exact Set.subset_biUnion_of_mem hV
  have key : ∀ (V : Subalgebra k K) (c : ℕ), ∃ S : Set K, V ∈ s → c ≤ a₀ + b₀ + 1 →
      S.Finite ∧ S ⊆ sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) ∧ (∀ x ∈ S, x ≠ 0) ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V,
        interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R = _root_.Desingularization.LogRegularModels.spanIn R S := by
    intro V c
    by_cases h : V ∈ s ∧ c ≤ a₀ + b₀ + 1
    · obtain ⟨S, hS⟩ := exists_finite_generators_weightIdeal hH (hsA V h.1) (hsY V h.1) h.2
      exact ⟨S, fun _ _ => hS⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose S hS using key
  exact ⟨s, S, hsfin, fun V hV => ⟨hsA V hV, hsY V hV⟩, hYs, fun V hV c hc => hS V c hV hc⟩
end

def weightedTuples (S : ℕ → Set K) (n d e : ℕ) : Set ((Fin d → ℕ) × (Fin d → K)) :=
  {p | (∀ l, p.1 l ≤ n) ∧ ∑ l, p.1 l = e ∧ ∀ l, p.2 l ∈ S (p.1 l)}

theorem weightedTuples_finite {S : ℕ → Set K} {n d e : ℕ} (hS : ∀ c ≤ n, (S c).Finite) : (weightedTuples S n d e).Finite := by
  refine Set.Finite.subset
    ((Set.Finite.pi (t := fun _ : Fin d => Set.Iic n) fun _ => Set.finite_Iic n).prod
      (Set.Finite.pi (t := fun _ : Fin d => ⋃ c ∈ Set.Iic n, S c) fun _ =>
        (Set.finite_Iic n).biUnion fun c hc => hS c hc)) ?_
  rintro ⟨a, g⟩ ⟨ha, -, hg⟩
  refine ⟨fun l _ => ha l, fun l _ => Set.mem_biUnion (ha l) (hg l)⟩

def tupleMonomial (F : GradedExtension k K L) {d : ℕ} (p : (Fin d → ℕ) × (Fin d → K)) : L := ∏ l, (F.embedding (p.2 l) * F.gradingElement ^ p.1 l)

theorem tupleMonomial_eq (F : GradedExtension k K L) {d : ℕ} (p : (Fin d → ℕ) × (Fin d → K)) :
    tupleMonomial F p = F.embedding (∏ l, p.2 l) * F.gradingElement ^ (∑ l, p.1 l) := by
  unfold tupleMonomial
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]

theorem isProductOfSections_tupleMonomial (F : GradedExtension k K L) {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S : ℕ → Set K} {n d e : ℕ}
    (hSs : ∀ c ≤ n, S c ⊆ sections V (E c)) (hS0 : ∀ c ≤ n, ∀ x ∈ S c, x ≠ 0) {p} (hp : p ∈ weightedTuples S n d e) :
    IsProductOfSections F.embedding F.gradingElement V E n d e (tupleMonomial F p) := by
  obtain ⟨ha, hsum, hg⟩ := hp
  exact ⟨p.1, ha, hsum, p.2, fun l => hSs _ (ha l) (hg l), fun l => hS0 _ (ha l) _ (hg l), rfl⟩

theorem prod_mem_span_prod_of_mem_span {R : Subalgebra k K} {S : ℕ → Set K} : ∀ (d : ℕ) (a : Fin d → ℕ) (g : Fin d → K),
    (∀ l, g l ∈ _root_.Desingularization.LogRegularModels.spanIn R (S (a l))) →
    ∏ l, g l ∈ Submodule.span R {x | ∃ g' : Fin d → K, (∀ l, g' l ∈ S (a l)) ∧ x = ∏ l, g' l} := by
  intro d
  induction d with
  | zero =>
    intro a g _
    refine Submodule.subset_span ⟨g, fun l => l.elim0, rfl⟩
  | succ d ih =>
    intro a g hg
    rw [Fin.prod_univ_succ]
    have h0 : g 0 ∈ Submodule.span R (S (a 0)) := hg 0
    have h1 := ih (fun l => a l.succ) (fun l => g l.succ) (fun l => hg l.succ)
    have hmul := Submodule.mul_mem_mul h0 h1
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_mono ?_ hmul
    rintro _ ⟨x, hx, y, ⟨g', hg', rfl⟩, rfl⟩
    refine ⟨Fin.cons x g', fun l => ?_, ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hx
      · simpa using hg' l
    · simp [Fin.prod_univ_succ]

theorem weightedPower_eq_span_tupleProducts {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {S : ℕ → Set K} {n d e : ℕ} {R : Subalgebra k K}
    (hE : ∀ c ≤ n, E c R = _root_.Desingularization.LogRegularModels.spanIn R (S c)) :
    coefficientPower E n d e R = _root_.Desingularization.LogRegularModels.spanIn R ((fun p => ∏ l, p.2 l) '' weightedTuples S n d e) := by
  show _root_.Desingularization.LogRegularModels.spanIn R _ = _
  simp only [_root_.Desingularization.LogRegularModels.spanIn]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, hsum, g, hg, rfl⟩
    have hg' : ∀ l, g l ∈ _root_.Desingularization.LogRegularModels.spanIn R (S (a l)) := fun l => by
      rw [← hE (a l) (ha l)]; exact hg l
    refine Submodule.span_mono ?_ (prod_mem_span_prod_of_mem_span d a g hg')
    rintro _ ⟨g', hg'', rfl⟩
    exact ⟨(a, g'), ⟨ha, hsum, hg''⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, ⟨ha, hsum, hg⟩, rfl⟩
    refine Submodule.subset_span ⟨p.1, ha, hsum, p.2, fun l => ?_, rfl⟩
    rw [hE _ (ha l)]
    exact Submodule.subset_span (hg l)

end Desingularization.WeakFactorization.InvariantCharts
