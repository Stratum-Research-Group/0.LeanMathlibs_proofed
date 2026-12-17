import Foliation.AllRanks.Global.Stages.FinalChartsGoodFromFreeTangent

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def HasStageActionOnTangent (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {A : Type u} [CommRing A] {n : ℕ}
    (D : StageDatum E A n) (C : Subalgebra k E) (T₁ : Submodule C (Derivation k C C)) : Prop :=
  ∃ (x : Fin n → D.M) (Y : Fin n → Fin D.Δ.rank → D.M) (η : Fin (Module.finrank K F) → Fin D.Δ.rank → D.M)
    (t : Fin (Module.finrank K F) → Derivation k E E) (u : D.M) (K₀ : ℕ),
    (∀ i, x i ∈ D.Δ.ideal) ∧ (∀ i, D.π (x i) = 0) ∧
    (∀ i i', D.Δ.action (Y i) (x i') = if i = i' then u ^ K₀ else 0) ∧
    (∀ j i, D.Δ.action (η j) (x i) = 0) ∧
    D.π u ≠ 0 ∧ (D.π u)⁻¹ ∈ C ∧ (∀ m, D.π m ∈ C) ∧
    (∀ h : Fin D.Δ.rank → D.M, ∃ (N : ℕ) (d : Fin (Module.finrank K F) → D.M), ∀ m,
      u ^ (N + K₀) * D.Δ.action h m =
        ∑ i, u ^ N * D.Δ.action h (x i) * D.Δ.action (Y i) m + ∑ j, d j * D.Δ.action (η j) m) ∧
    (∀ j m, t j (D.π m) = D.π (D.Δ.action (η j) m)) ∧
    (∀ j, t j ∈ InvariantIdeals.derivationExtensions K F C T₁)

theorem map_act_eq_sum_of_decomposition (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {A : Type u} [CommRing A] {n : ℕ}
    (D : StageDatum E A n) (x : Fin n → D.M) (Y : Fin n → Fin D.Δ.rank → D.M)
    (η : Fin (Module.finrank K F) → Fin D.Δ.rank → D.M) (t : Fin (Module.finrank K F) → Derivation k E E) (u : D.M)
    (K₀ : ℕ) (hu0 : D.π u ≠ 0) (ht : ∀ j m, t j (D.π m) = D.π (D.Δ.action (η j) m)) (h : Fin D.Δ.rank → D.M) (N : ℕ)
    (d : Fin (Module.finrank K F) → D.M)
    (hdec : ∀ m, u ^ (N + K₀) * D.Δ.action h m =
      ∑ i, u ^ N * D.Δ.action h (x i) * D.Δ.action (Y i) m + ∑ j, d j * D.Δ.action (η j) m) :
    ∀ m, D.π (D.Δ.action h m) = ∑ i, D.π (D.Δ.action h (x i)) * ((D.π u)⁻¹ ^ K₀ * D.π (D.Δ.action (Y i) m)) +
      ∑ j, (D.π (d j) * (D.π u)⁻¹ ^ (N + K₀)) * t j (D.π m) := by
  intro m
  have h1 := congrArg D.π (hdec m)
  simp only [map_add, map_mul, map_pow, map_sum] at h1
  have hu : ∀ p : ℕ, D.π u ^ p * (D.π u)⁻¹ ^ p = 1 := fun p => by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
  calc D.π (D.Δ.action h m) = (D.π u)⁻¹ ^ (N + K₀) * (D.π u ^ (N + K₀) * D.π (D.Δ.action h m)) := by
        rw [← mul_assoc, mul_comm ((D.π u)⁻¹ ^ (N + K₀)), hu, one_mul]
    _ = _ := by
        rw [h1, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          calc (D.π u)⁻¹ ^ (N + K₀) * (D.π u ^ N * D.π (D.Δ.action h (x i)) * D.π (D.Δ.action (Y i) m))
              = (D.π u ^ N * (D.π u)⁻¹ ^ N) * (D.π (D.Δ.action h (x i)) * ((D.π u)⁻¹ ^ K₀ * D.π (D.Δ.action (Y i) m))) := by
                rw [pow_add]; ring
            _ = _ := by rw [hu, one_mul]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [ht j m]; ring

theorem lmu_subset_derivationSpan_derivationExtensions_of_hasStageActionOnTangent [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) {A : Type u} [CommRing A] {n : ℕ}
    (D : StageDatum E A n) (B : Subalgebra k E)
    (hBfr : ∀ b ∈ B, b ∈ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range D.π)))
    (hKB : ∀ a : K, (a : E) ∈ fracE B) {g : E} (hg : g ∈ B)
    (hpg : ∀ (K' : IntermediateField k E) (s : Finset E), (∀ x ∈ s, IsAlgebraic (InvariantIdeals.fractionFieldIn B) x) →
      K' = IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn B : Set E) ∪ (s : Set E)) →
      ∀ μ : AddValuation K' (WithTop ℤ), InvariantIdeals.IsDivisorialCenteredOver K' B (idealOnChart K X π B) μ →
      ∀ θ ∈ InvariantIdeals.foliationValuationLattice K F K' μ, ∃ (L : ℕ) (Y : Fin L → Fin D.Δ.rank → D.M) (c : Fin L → E),
        (∀ l, c l ∈ InvariantIdeals.valuationRingIn K' μ) ∧ ∀ m, θ (D.π m) = ∑ l, c l * D.π (D.Δ.action (Y l) m))
    (T₁ : Submodule (awayE B g) (Derivation k (awayE B g) (awayE B g))) (hG : HasStageActionOnTangent K F D (awayE B g) T₁) :
    ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn (awayE B g)) (WithTop ℤ),
      InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn (awayE B g)) (awayE B g) (idealOnChart K X π (awayE B g)) μ →
      InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn (awayE B g)) μ ⊆
        InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (awayE B g)) μ) (InvariantIdeals.derivationExtensions K F (awayE B g) T₁) := by
  classical
  intro μ hμ θ hθ
  obtain ⟨x, Y, η, t, u, K₀, -, hx0, -, -, hu0, hui, hπC, hdec, ht, htT⟩ := hG
  have hfr : InvariantIdeals.fractionFieldIn (awayE B g) =
      IntermediateField.adjoin k ((InvariantIdeals.fractionFieldIn B : Set E) ∪ ((∅ : Finset E) : Set E)) := by
    rw [Finset.coe_empty, Set.union_empty, show awayE B g = InvariantIdeals.awayIn B g from rfl, InvariantIdeals.fractionFieldIn_awayIn hg]
    exact le_antisymm (fun z hz => IntermediateField.subset_adjoin k _ hz)
      (IntermediateField.adjoin_le_iff.2 le_rfl)
  have hBC : B ≤ awayE B g := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hcent : InvariantIdeals.IsDivisorialCenteredOver (InvariantIdeals.fractionFieldIn (awayE B g)) B (idealOnChart K X π B) μ :=
    ⟨hμ.1, fun z hz => hμ.2.1 z (hBC hz), fun z hz => hμ.2.2 z (idealOnChart_subset_of_le' K X π hBC hz)⟩
  obtain ⟨L, Y', c, hc, heq⟩ := hpg _ ∅ (by simp) hfr μ hcent θ hθ
  have hd := fun l => hdec (Y' l)
  choose N d hd using hd
  have hdl : ∀ l m, D.π (D.Δ.action (Y' l) m) =
      ∑ i, D.π (D.Δ.action (Y' l) (x i)) * ((D.π u)⁻¹ ^ K₀ * D.π (D.Δ.action (Y i) m)) +
      ∑ j, (D.π (d l j) * (D.π u)⁻¹ ^ (N l + K₀)) * t j (D.π m) :=
    fun l => map_act_eq_sum_of_decomposition K F D x Y η t u K₀ hu0 ht (Y' l) (N l) (d l) (hd l)
  have htest : ∀ i, ∑ l, c l * D.π (D.Δ.action (Y' l) (x i)) = 0 := fun i => by
    rw [← heq (x i), hx0 i, map_zero]
  let Ej : Fin (Module.finrank K F) → E := fun j => ∑ l, c l * (D.π (d l j) * (D.π u)⁻¹ ^ (N l + K₀))
  have hagree : ∀ m, θ (D.π m) = (∑ j, Ej j • t j) (D.π m) := by
    intro m
    rw [heq m, InvariantIdeals.derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun l _ => congrArg (c l * ·) (hdl l m))]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h0 : ∑ l, ∑ i, c l * (D.π (D.Δ.action (Y' l) (x i)) * ((D.π u)⁻¹ ^ K₀ * D.π (D.Δ.action (Y i) m))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      calc ∑ l, c l * (D.π (D.Δ.action (Y' l) (x i)) * ((D.π u)⁻¹ ^ K₀ * D.π (D.Δ.action (Y i) m)))
          = (∑ l, c l * D.π (D.Δ.action (Y' l) (x i))) * ((D.π u)⁻¹ ^ K₀ * D.π (D.Δ.action (Y i) m)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by rw [htest i, zero_mul]
    rw [h0, zero_add, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = (∑ l, c l * (D.π (d l j) * (D.π u)⁻¹ ^ (N l + K₀))) * t j (D.π m)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hKD : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range D.π)) := by
    intro z hz
    obtain ⟨p, hp, q, hq, -, e⟩ := hKB ⟨z, hz⟩
    rw [show z = ((⟨z, hz⟩ : K) : E) from rfl, e]
    exact (InvariantIdeals.fractionFieldIn _).div_mem (hBfr p hp) (hBfr q hq)
  have hθeq : θ = ∑ j, Ej j • t j :=
    InvariantIdeals.derivation_eq_of_eq_on_generators K hK (Algebra.adjoin k (Set.range D.π)) hKD D.π rfl θ _ hagree
  have hO : ∀ z ∈ awayE B g, z ∈ InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (awayE B g)) μ := hμ.2.1
  refine ⟨Module.finrank K F, Ej, t, fun j => ?_, htT, hθeq⟩
  refine InvariantIdeals.valuationRingIn_sum _ μ _ _ fun l _ => InvariantIdeals.valuationRingIn_mul _ μ (hc l) (InvariantIdeals.valuationRingIn_mul _ μ (hO _ (hπC _)) ?_)
  exact hO _ ((awayE B g).pow_mem hui _)

end Foliation.AllRanks.Global.Stages
