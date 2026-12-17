import Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.SideHypotheses.SideHypothesesStructure
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {i : K →ₐ[k] L} {ν : L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {W : _root_.Desingularization.LogRegularModels.Model k L} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k L} {G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1}

theorem isOpenIn_self (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k L} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  exact ⟨subset_rfl, fun R hR => hV.pt hW hR⟩

theorem spanIn_ideal_eq (h : SideHypotheses i ν Y W J G) {R' : Subalgebra k L} (hR' : R' ∈ W) : _root_.Desingularization.LogRegularModels.spanIn R' (J R') = J R' := by
  exact (h.ideal_axioms.at_pt (isOpenIn_self h.variety_axioms h.isVariety_total) h.isIdeal hR').2.1

theorem mul_mem_ideal (h : SideHypotheses i ν Y W J G) {R' : Subalgebra k L} (hR' : R' ∈ W) {x y : L} (hy : y ∈ R')
    (hx : x ∈ J R') : y * x ∈ J R' := by
  have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn R' (J R') := by
    rw [spanIn_ideal_eq h hR']
    exact hx
  rw [← spanIn_ideal_eq h hR']
  exact Submodule.smul_mem _ (⟨y, hy⟩ : R') hx'

private theorem mem_coefficientIdeal_iff {g : K} {a : ℕ} {R : Subalgebra k K} :
    g ∈ coefficientIdeal i ν W J a R ↔ ∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → ν ∈ R' → i g * ν ^ a ∈ J R' :=
  Iff.rfl

theorem coefficientIdeal_subset_succ (h : SideHypotheses i ν Y W J G) (a : ℕ) (R : Subalgebra k K) :
    coefficientIdeal i ν W J a R ⊆ coefficientIdeal i ν W J (a + 1) R := by
  intro g hg
  rw [mem_coefficientIdeal_iff] at hg ⊢
  intro R' hR' hov hν
  have e : i g * ν ^ (a + 1) = ν * (i g * ν ^ a) := by ring
  rw [e]
  exact mul_mem_ideal h hR' hν (hg R' hR' hov hν)

theorem coefficientIdeal_mono (h : SideHypotheses i ν Y W J G) {a b : ℕ} (hab : a ≤ b) (R : Subalgebra k K) :
    coefficientIdeal i ν W J a R ⊆ coefficientIdeal i ν W J b R := by
  induction hab with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (coefficientIdeal_subset_succ h _ R)

theorem coefficientIdeal_isIdeal (h : SideHypotheses i ν Y W J G) (hnz : ∀ R ∈ Y, ∃ f ∈ coefficientIdeal i ν W J 0 R, f ≠ 0) (a : ℕ) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (coefficientIdeal i ν W J a) := by
  intro A hA hAY
  obtain ⟨S, σ, n, hSf, hσ, -, hcoef, -⟩ := exists_generators_on_chart h hA hAY
  refine ⟨σ '' {s | s ∈ S ∧ n s ≤ a}, (hSf.subset (t := {s | s ∈ S ∧ n s ≤ a}) (by intro s hs; exact hs.1)).image σ, ?_, ?_, fun R hR => hcoef a R hR⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (hσ s hs.1).1
  · by_contra hcon
    push Not at hcon
    have hR0 : _root_.Desingularization.LogRegularModels.localizationAt A ⊥ ∈ _root_.Desingularization.LogRegularModels.spec A :=
      ⟨⊥, Ideal.isPrime_bot, rfl⟩
    obtain ⟨f, hf, hf0⟩ := hnz _ (hAY hR0)
    have hfa := coefficientIdeal_mono h (Nat.zero_le a) _ hf
    rw [hcoef a _ hR0] at hfa
    have hbot : Submodule.span (↥(_root_.Desingularization.LogRegularModels.localizationAt A ⊥)) (σ '' {s | s ∈ S ∧ n s ≤ a}) = ⊥ :=
      Submodule.span_eq_bot.mpr hcon
    have hmem : f ∈ Submodule.span (↥(_root_.Desingularization.LogRegularModels.localizationAt A ⊥)) (σ '' {s | s ∈ S ∧ n s ≤ a}) := hfa
    rw [hbot, Submodule.mem_bot] at hmem
    exact hf0 hmem

theorem coefficientIdeals_stabilize_and_generate (h : SideHypotheses i ν Y W J G) :
    ∃ a₀ : ℕ, (∀ a, a₀ ≤ a → ∀ R ∈ Y, coefficientIdeal i ν W J a R = coefficientIdeal i ν W J a₀ R) ∧
      (∀ R ∈ Y, ∀ g, g ∈ coefficientIdeal i ν W J a₀ R ↔ ∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → _root_.Desingularization.LogRegularModels.IsUnitIn R' ν → i g ∈ J R') ∧
      (∀ R ∈ Y, ∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → ν ∈ R' →
        J R' = _root_.Desingularization.LogRegularModels.spanIn R' {f | ∃ a : ℕ, ∃ g ∈ coefficientIdeal i ν W J a R, f = i g * ν ^ a}) := by
  classical
  obtain ⟨⟨s, hsf, -, hsA, hYs⟩, -⟩ := h.isVariety_base
  have hAY : ∀ A ∈ s, _root_.Desingularization.LogRegularModels.spec A ⊆ Y := by
    intro A hA R hR
    rw [hYs]
    exact Set.mem_biUnion hA hR
  have hcov : ∀ R ∈ Y, ∃ A ∈ s, R ∈ _root_.Desingularization.LogRegularModels.spec A := by
    intro R hR
    rw [hYs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
    exact ⟨A, hA, hRA⟩
  have hQ : ∀ A ∈ s, ∃ b : ℕ, ∃ (S : Set L) (σ : L → K) (n : L → ℕ),
      (∀ a, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A,
        coefficientIdeal i ν W J a R = _root_.Desingularization.LogRegularModels.spanIn R (σ '' {x | x ∈ S ∧ n x ≤ a})) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∀ g : K,
        (∀ R' ∈ W, BirationalCobordism.LiesOver i R' R → _root_.Desingularization.LogRegularModels.IsUnitIn R' ν → i g ∈ J R') →
          g ∈ _root_.Desingularization.LogRegularModels.spanIn R (σ '' S)) ∧
      ∀ x ∈ S, n x ≤ b := by
    intro A hA
    obtain ⟨S, σ, n, hSf, -, -, h3, h4⟩ := exists_generators_on_chart h (hsA A hA) (hAY A hA)
    obtain ⟨b, hb⟩ := (hSf.image n).bddAbove
    exact ⟨b, S, σ, n, h3, h4, fun x hx => hb ⟨x, hx, rfl⟩⟩
  choose! bA hbA using hQ
  obtain ⟨a₀, ha₀⟩ := (hsf.image bA).bddAbove
  have hle : ∀ A ∈ s, bA A ≤ a₀ := fun A hA => ha₀ ⟨A, hA, rfl⟩
  have hfull : ∀ {S : Set L} {n : L → ℕ} {b a : ℕ}, (∀ x ∈ S, n x ≤ b) → b ≤ a → {x | x ∈ S ∧ n x ≤ a} = S :=
    fun hb hab => Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, (hb x hx).trans hab⟩⟩
  refine ⟨a₀, ?_, ?_, ?_⟩
  · intro a ha R hR
    obtain ⟨A, hA, hRA⟩ := hcov R hR
    obtain ⟨S, σ, n, h3, -, hb⟩ := hbA A hA
    rw [h3 a R hRA, h3 a₀ R hRA, hfull hb ((hle A hA).trans ha), hfull hb (hle A hA)]
  · intro R hR g
    constructor
    · intro hg R' hR' hov hU
      obtain ⟨hν, hν0, hνi⟩ := hU
      have h1 := mul_mem_ideal h hR' (pow_mem hνi a₀) ((mem_coefficientIdeal_iff.mp hg) R' hR' hov hν)
      have e : ν⁻¹ ^ a₀ * (i g * ν ^ a₀) = i g := by
        rw [inv_pow, ← mul_assoc, mul_comm ((ν ^ a₀)⁻¹) (i g), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hν0), mul_one]
      rwa [e] at h1
    · intro hg
      obtain ⟨A, hA, hRA⟩ := hcov R hR
      obtain ⟨S, σ, n, h3, h4, hb⟩ := hbA A hA
      rw [h3 a₀ R hRA, hfull hb (hle A hA)]
      exact h4 R hRA g hg
  · intro R hR R' hR' hov hν
    obtain ⟨A, hA, hRA⟩ := hcov R hR
    obtain ⟨S, σ, n, -, h1, h2, h3, -⟩ := exists_generators_on_chart h (hsA A hA) (hAY A hA)
    have hR'A := mem_spec_adjoinParameter h (hAY A hA) hRA hR' hov hν
    have hSF : S ⊆ {f | ∃ a : ℕ, ∃ g ∈ coefficientIdeal i ν W J a R, f = i g * ν ^ a} := by
      intro x hx
      refine ⟨n x, σ x, ?_, (h1 x hx).2⟩
      rw [h3 (n x) R hRA]
      exact Submodule.subset_span ⟨x, ⟨hx, le_rfl⟩, rfl⟩
    have hFJ : {f | ∃ a : ℕ, ∃ g ∈ coefficientIdeal i ν W J a R, f = i g * ν ^ a} ⊆ J R' := by
      rintro f ⟨a, g, hg, rfl⟩
      exact (mem_coefficientIdeal_iff.mp hg) R' hR' hov hν
    apply Set.Subset.antisymm
    · rw [h2 R' hR'A]
      intro x hx
      exact Submodule.span_mono hSF hx
    · intro f hf
      have hf' : f ∈ _root_.Desingularization.LogRegularModels.spanIn R' (J R') := Submodule.span_mono hFJ hf
      rwa [spanIn_ideal_eq h hR'] at hf'

end Desingularization.WeakFactorization.CobordismExistence.ParameterCharts
