import Foliation.AllRanks.Global.Stages.ResolutionInCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem awayE_one (B : Subalgebra k E) : awayE B 1 = B := by
  unfold awayE
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hx
    · rw [Set.mem_singleton_iff, inv_one] at hx
      rw [hx]; exact B.one_mem
  · intro x hx
    exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem autImage_one (B : Subalgebra k E) : autImage K 1 B = B := by
  unfold autImage
  have : ((1 : E ≃ₐ[K] E).toAlgHom.restrictScalars k) = AlgHom.id k E := AlgHom.ext fun _ => rfl
  rw [this, Subalgebra.map_id]

theorem autImage_autImage (σ τ : E ≃ₐ[K] E) (B : Subalgebra k E) : autImage K σ (autImage K τ B) = autImage K (τ.trans σ) B := by
  unfold autImage
  rw [Subalgebra.map_map]
  rfl

theorem isSystemChart_member (CS : ChartFamily k E) (c : CS.ι) : IsSystemChart K CS (CS.chart c) :=
  ⟨c, 1, 1, (CS.chart c).one_mem, one_ne_zero, by rw [awayE_one, autImage_one]⟩

theorem isSystemChart_awayE_member (CS : ChartFamily k E) (c : CS.ι) {g : E} (hg : g ∈ CS.chart c) (hg0 : g ≠ 0) :
    IsSystemChart K CS (awayE (CS.chart c) g) :=
  ⟨c, 1, g, hg, hg0, by rw [autImage_one]⟩

theorem IsSystemChart.autImage {CS : ChartFamily k E} {B : Subalgebra k E} (h : IsSystemChart K CS B) (σ : E ≃ₐ[K] E) :
    IsSystemChart K CS (Stages.autImage K σ B) := by
  obtain ⟨c, τ, g, hg, hg0, rfl⟩ := h
  exact ⟨c, τ.trans σ, g, hg, hg0, autImage_autImage K σ τ _⟩

theorem exists_mul_inv_pow_of_mem_awayE {C : Subalgebra k E} {g0 : E} (hg0C : g0 ∈ C) (hg0 : g0 ≠ 0) {x : E}
    (hx : x ∈ awayE C g0) : ∃ b ∈ C, ∃ m : ℕ, x = b * g0⁻¹ ^ m := by
  unfold awayE at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨y, hy, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨1, C.one_mem, 1, by rw [hy]; simp⟩
  | algebraMap r => exact ⟨algebraMap k E r, C.algebraMap_mem r, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨b1, hb1, m1, rfl⟩ := ha
    obtain ⟨b2, hb2, m2, rfl⟩ := hb
    refine ⟨b1 * g0 ^ m2 + b2 * g0 ^ m1, C.add_mem (C.mul_mem hb1 (C.pow_mem hg0C _))
      (C.mul_mem hb2 (C.pow_mem hg0C _)), m1 + m2, ?_⟩
    have h1 := pow_ne_zero m1 hg0
    have h2 := pow_ne_zero m2 hg0
    simp only [inv_pow, pow_add]
    field_simp
  | mul a b _ _ ha hb =>
    obtain ⟨b1, hb1, m1, rfl⟩ := ha
    obtain ⟨b2, hb2, m2, rfl⟩ := hb
    exact ⟨b1 * b2, C.mul_mem hb1 hb2, m1 + m2, by ring⟩

theorem awayE_awayE {C : Subalgebra k E} {g0 b : E} (hg0C : g0 ∈ C) (hbC : b ∈ C) (hg0 : g0 ≠ 0)
    (hb : b ≠ 0) (m : ℕ) : awayE (awayE C g0) (b * g0⁻¹ ^ m) = awayE C (g0 * b) := by
  have hCl : ∀ x ∈ C, x ∈ awayE C (g0 * b) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : (g0 * b)⁻¹ ∈ awayE C (g0 * b) := Algebra.subset_adjoin (Or.inr rfl)
  apply le_antisymm
  · unfold awayE
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    ·
      have hle : Algebra.adjoin k ((C : Set E) ∪ {g0⁻¹}) ≤ awayE C (g0 * b) := by
        rw [Algebra.adjoin_le_iff]
        rintro y (hy | hy)
        · exact hCl y hy
        · rw [Set.mem_singleton_iff] at hy
          have : y = b * (g0 * b)⁻¹ := by rw [hy]; field_simp
          rw [this]; exact Subalgebra.mul_mem _ (hCl b hbC) hinv
      exact hle hx
    · rw [Set.mem_singleton_iff] at hx
      have : x = g0 ^ (m + 1) * (g0 * b)⁻¹ := by
        have h1 := pow_ne_zero m hg0
        rw [hx]; simp only [inv_pow, pow_succ]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hCl g0 hg0C) _) hinv
  · unfold awayE
    rw [Algebra.adjoin_le_iff]
    have hCC : ∀ x ∈ C, x ∈ Algebra.adjoin k ((Algebra.adjoin k ((C : Set E) ∪ {g0⁻¹}) : Set E) ∪ {(b * g0⁻¹ ^ m)⁻¹}) :=
      fun x hx => Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
    have hg : g0⁻¹ ∈ Algebra.adjoin k ((Algebra.adjoin k ((C : Set E) ∪ {g0⁻¹}) : Set E) ∪ {(b * g0⁻¹ ^ m)⁻¹}) :=
      Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
    have hw : (b * g0⁻¹ ^ m)⁻¹ ∈ Algebra.adjoin k ((Algebra.adjoin k ((C : Set E) ∪ {g0⁻¹}) : Set E) ∪ {(b * g0⁻¹ ^ m)⁻¹}) :=
      Algebra.subset_adjoin (Or.inr rfl)
    rintro x (hx | hx)
    · exact hCC x hx
    · rw [Set.mem_singleton_iff] at hx
      have : x = g0⁻¹ ^ (m + 1) * (b * g0⁻¹ ^ m)⁻¹ := by
        have h1 := pow_ne_zero m hg0
        rw [hx]; simp only [inv_pow, pow_succ]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hg _) hw

theorem autImage_awayE (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (h : E) :
    autImage K σ (awayE D h) = awayE (autImage K σ D) (σ h) := by
  unfold autImage awayE
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton]
  congr 2
  simp [map_inv₀]

theorem IsSystemChart.awayE {CS : ChartFamily k E} {B : Subalgebra k E} (h : IsSystemChart K CS B) {g : E} (hg : g ∈ B)
    (hg0 : g ≠ 0) : IsSystemChart K CS (Stages.awayE B g) := by
  obtain ⟨c, σ, g0, hg0C, hg00, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.1 hg
  obtain ⟨b, hbC, m, rfl⟩ := exists_mul_inv_pow_of_mem_awayE hg0C hg00 hg'
  have hb : b ≠ 0 := by
    rintro rfl
    apply hg0
    simp
  refine ⟨c, σ, g0 * b, (CS.chart c).mul_mem hg0C hbC, mul_ne_zero hg00 hb, ?_⟩
  have e1 := autImage_awayE K σ (Stages.awayE (CS.chart c) g0) (b * g0⁻¹ ^ m)
  rw [awayE_awayE hg0C hbC hg00 hb m] at e1
  rw [e1]
  rfl

end Foliation.AllRanks.Global.Stages
