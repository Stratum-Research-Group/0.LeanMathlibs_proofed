import Foliation.AllRanks.Global.KummerCharts.KummerChartBasic
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealDefinitions

universe u

namespace Foliation.AllRanks.Global.KummerCharts

open Statement.RationalCharts

section Bridge

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerChart_eq_normalizationIn (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) : kummerChart K A G m h e = InvariantIdeals.normalizationIn A (kummerField K G m h e) := rfl

theorem spanIn_subset_spanIn_of_le {A C : Subalgebra k E} (hAC : A ≤ C) (P : Set E) :
    Desingularization.LogRegularModels.spanIn A P ⊆ Desingularization.LogRegularModels.spanIn C P := by
  intro x hx
  show x ∈ (Submodule.span C P : Submodule C E)
  have hx' : x ∈ (Submodule.span A P : Submodule A E) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy =>
      have h1 := Submodule.smul_mem (Submodule.span C P) (⟨(a : E), hAC a.2⟩ : C) hy
      rw [Subalgebra.smul_def] at h1 ⊢
      exact h1

theorem kummerChartExtIdeal_eq_piIdeal (K : IntermediateField k E) (A : Subalgebra k E) (P : Set E) (hPA : P ⊆ A)
    (hAK : ∀ a ∈ A, a ∈ K) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    kummerChartExtIdeal K A (InvariantIdeals.boundaryIdeal A P) G m h e = InvariantIdeals.boundaryIdeal (kummerChart K A G m h e) P := by
  have hAC := le_kummerChart K A G m h e hAK
  have hPC : P ⊆ kummerChart K A G m h e := fun x hx => hAC (hPA hx)
  apply le_antisymm
  · rw [kummerChartExtIdeal, Ideal.span_le]
    rintro y ⟨a, ha, hay⟩
    rw [SetLike.mem_coe, InvariantIdeals.mem_boundaryIdeal_iff _ _ hPC, ← hay]
    rw [InvariantIdeals.mem_boundaryIdeal_iff _ _ hPA] at ha
    exact spanIn_subset_spanIn_of_le hAC P ha
  · rw [InvariantIdeals.boundaryIdeal, Ideal.span_le]
    intro y hy
    apply Ideal.subset_span
    exact ⟨⟨(y : E), hPA hy⟩, Ideal.subset_span hy, rfl⟩

theorem mem_tsharp_kummerChart_iff (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k E) (P : Set E) (hPA : P ⊆ A) (hAK : ∀ a ∈ A, a ∈ K) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e)) :
    θ ∈ InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P ↔
      θ ∈ foliationOn K F (kummerChart K A G m h e) ∧
        ∀ y ∈ kummerChartExtIdeal K A (InvariantIdeals.boundaryIdeal A P) G m h e, θ y ∈ kummerChartExtIdeal K A (InvariantIdeals.boundaryIdeal A P) G m h e := by
  rw [kummerChartExtIdeal_eq_piIdeal K A P hPA hAK]
  have hPC : P ⊆ kummerChart K A G m h e := fun x hx => le_kummerChart K A G m h e hAK (hPA hx)
  show (θ ∈ foliationOn K F (kummerChart K A G m h e) ∧ ∀ x : kummerChart K A G m h e,
      (x : E) ∈ Desingularization.LogRegularModels.spanIn (kummerChart K A G m h e) P →
        ((θ x : kummerChart K A G m h e) : E) ∈ Desingularization.LogRegularModels.spanIn (kummerChart K A G m h e) P) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    rw [InvariantIdeals.mem_boundaryIdeal_iff _ _ hPC] at hy ⊢
    exact h2 y hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    exact (InvariantIdeals.mem_boundaryIdeal_iff _ _ hPC _).1 (h2 y ((InvariantIdeals.mem_boundaryIdeal_iff _ _ hPC y).2 hy))

def KummerChartIsAdmissibleCover (K : IntermediateField k E) (A : Subalgebra k E) (P : Set E) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e → P ⊆ A →
    InvariantIdeals.IsAdmissibleCover A (kummerChart K A G m h e) P

def KummerGroupActsOnLogDerivationsAndCentredValuations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E) (P : Set E)
    {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e → P ⊆ A → ∀ σ : KummerGroup K G m h e,
    (∀ θ ∈ InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P,
      ∃ θ' ∈ InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P,
        ∀ x y : kummerChart K A G m h e, (y : E) = kummerAct σ x →
          ((θ' y : kummerChart K A G m h e) : E) = kummerAct σ (θ x)) ∧
    (∀ μ : AddValuation (InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) (WithTop ℤ),
      InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) (kummerChart K A G m h e) P μ →
      ∃ μ' : AddValuation (InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) (WithTop ℤ),
        InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) (kummerChart K A G m h e) P μ' ∧
        ∀ x y : InvariantIdeals.fractionFieldIn (kummerChart K A G m h e), (y : E) = kummerAct σ x → μ' y = μ x)

end Bridge

end Foliation.AllRanks.Global.KummerCharts
