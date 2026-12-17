import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafDivisorColumns
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeBaseChangeSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.LeafZeroPartEquiv
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ColumnCanonicity
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
  (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
  (a : A') (ha : algebraMap A' (FractionRing A') a ≠ 0) (X₁ X₂ : Set (FractionRing A'))

include hkA' ha in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mul_mem_adjoin (y : FractionRing A')
    (hy : y ∈ Algebra.adjoin k (X₁ ∪ X₂ ∪
      (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}))) :
    ∃ m : ℕ, algebraMap A' (FractionRing A') a ^ m * y ∈ Algebra.adjoin A' (X₁ ∪ X₂) := by
  have hα : algebraMap A' (FractionRing A') a ∈ Algebra.adjoin A' (X₁ ∪ X₂) := Subalgebra.algebraMap_mem _ a
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | hx) | hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl hx)⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inr hx)⟩
    · refine hx.elim fun b hb => ⟨0, ?_⟩
      rw [pow_zero, one_mul, ← hb]; exact Subalgebra.algebraMap_mem _ b
    · refine ⟨1, ?_⟩
      rw [Set.mem_singleton_iff.mp hx, pow_one, mul_inv_cancel₀ ha]; exact Subalgebra.one_mem _
  | algebraMap c =>
    refine (hkA' c).elim fun b hb => ⟨0, ?_⟩
    rw [pow_zero, one_mul, ← hb]; exact Subalgebra.algebraMap_mem _ b
  | add x y _ _ hx hy =>
    refine hx.elim fun m₁ h₁ => hy.elim fun m₂ h₂ => ⟨m₁ + m₂, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (m₁ + m₂) * (x + y) =
        algebraMap A' (FractionRing A') a ^ m₂ * (algebraMap A' (FractionRing A') a ^ m₁ * x) +
          algebraMap A' (FractionRing A') a ^ m₁ * (algebraMap A' (FractionRing A') a ^ m₂ * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hα _) h₁)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hα _) h₂)
  | mul x y _ _ hx hy =>
    refine hx.elim fun m₁ h₁ => hy.elim fun m₂ h₂ => ⟨m₁ + m₂, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (m₁ + m₂) * (x * y) =
        (algebraMap A' (FractionRing A') a ^ m₁ * x) * (algebraMap A' (FractionRing A') a ^ m₂ * y) := by ring
    rw [e]; exact Subalgebra.mul_mem _ h₁ h₂

include hkA' ha in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mul_mem_span_adjoin (Y : Set (FractionRing A')) (y : FractionRing A')
    (hy : y ∈ Submodule.span (Algebra.adjoin k (X₁ ∪ X₂ ∪
      (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}))) Y) :
    ∃ m : ℕ, algebraMap A' (FractionRing A') a ^ m * y ∈ Submodule.span (Algebra.adjoin A' (X₁ ∪ X₂)) Y := by
  have hα : algebraMap A' (FractionRing A') a ∈ Algebra.adjoin A' (X₁ ∪ X₂) := Subalgebra.algebraMap_mem _ a
  have hsm : ∀ (m : ℕ) (z : FractionRing A'), z ∈ Submodule.span (Algebra.adjoin A' (X₁ ∪ X₂)) Y →
      algebraMap A' (FractionRing A') a ^ m * z ∈ Submodule.span (Algebra.adjoin A' (X₁ ∪ X₂)) Y := by
    intro m z hz
    have := Submodule.smul_mem _ (⟨_, Subalgebra.pow_mem _ hα m⟩ : Algebra.adjoin A' (X₁ ∪ X₂)) hz
    exact this
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun m₁ h₁ => hy.elim fun m₂ h₂ => ⟨m₁ + m₂, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (m₁ + m₂) * (x + y) =
        algebraMap A' (FractionRing A') a ^ m₂ * (algebraMap A' (FractionRing A') a ^ m₁ * x) +
          algebraMap A' (FractionRing A') a ^ m₁ * (algebraMap A' (FractionRing A') a ^ m₂ * y) := by ring
    rw [e]; exact Submodule.add_mem _ (hsm _ _ h₁) (hsm _ _ h₂)
  | smul s x _ hx =>
    refine hx.elim fun m₂ h₂ => ?_
    refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mul_mem_adjoin hkA' a ha X₁ X₂ s s.2).elim fun m₁ h₁ => ⟨m₁ + m₂, ?_⟩
    have e : algebraMap A' (FractionRing A') a ^ (m₁ + m₂) * (s • x) =
        (algebraMap A' (FractionRing A') a ^ m₁ * s) * (algebraMap A' (FractionRing A') a ^ m₂ * x) := by
      rw [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]
    have := Submodule.smul_mem _ (⟨_, h₁⟩ : Algebra.adjoin A' (X₁ ∪ X₂)) h₂
    exact this

end

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_list {α : Type u} (P : α → ℕ → Prop) (hmono : ∀ x m m', m ≤ m' → P x m → P x m') :
    ∀ l : List α, (∀ x ∈ l, ∃ m, P x m) → ∃ M, ∀ x ∈ l, P x M
  | [], _ => ⟨0, fun x hx => by simp at hx⟩
  | x :: l, h => by
    refine (h x (List.mem_cons_self)).elim fun m hm => ?_
    refine (exists_uniform_bound_list P hmono l (fun y hy => h y (List.mem_cons_of_mem _ hy))).elim fun M hM => ?_
    refine ⟨m + M, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with e | hy'
    · rw [e]; exact hmono _ _ _ (Nat.le_add_right _ _) hm
    · exact hmono _ _ _ (Nat.le_add_left _ _) (hM y hy')

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
  {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_baseChange (φ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A')) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N) :
    ∀ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B N.chart, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A') r := by
  intro t ht
  have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B N.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A') r := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · refine hx.elim fun f hf => ?_
      rw [← hf.2]
      beta_reduce
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ofCoeff_mapRange_eq_laurentMap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.eq_single_coeff_zero h.2.1 h.2.2.1 hf.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap, mapRingHom_single]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _
    · refine hx.elim fun b hb => ?_
      rw [← hb.2]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _
  exact hle ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_single_zero (φ : FractionRing A →+* FractionRing A') (c : FractionRing A) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) (single 0 c) = single 0 (φ c) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap, mapRingHom_single]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_mem_baseChangeSubalgebra (φ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A')) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hx : x ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ofCoeff_mapRange_eq_laurentMap]
  exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mul_mem_span_of_mul_mem_span {A' K' : Type u} [CommRing A'] [Field K'] [Algebra A' K'] (S' : Subalgebra A' K')
    (Y Z : Set K') (β : K') (hβ : ∀ y ∈ Y, β * y ∈ Submodule.span S' Z) :
    ∀ x ∈ Submodule.span S' Y, β * x ∈ Submodule.span S' Z := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hβ y hy
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul s x _ hx =>
    have e : β * (s • x) = s • (β * x) := by rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_adjoin_baseChange (φ₁ φ₂ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A')) (N₁ N₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (h₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N₁) (h₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N₂) :
    ∀ t ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N₁.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N₂.chart),
      t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A') r := by
  intro t ht
  have hle : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N₁.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N₂.chart) ≤
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k (FractionRing A') r := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_baseChange φ₁ B N₁ h₁ x hx
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_baseChange φ₂ B N₂ h₂ x hx
  exact hle ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_canonical (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (P' : Ideal A') [P'.IsPrime] (a : A') (ha : a ∉ P') (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (N₁ N₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (h₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N₁) (h₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafNode N₂)
    (hTS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap A' (FractionRing A')) ∪
          {(algebraMap A' (FractionRing A') a)⁻¹}) N₁.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) N₂.chart)) :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) = (fun x => AddMonoidAlgebra.single 0 x) ''
      (Algebra.adjoin k ((φ₁ '' (N₁.constants : Set (FractionRing A))) ∪ φ₂ '' (N₂.constants : Set (FractionRing A)) ∪
        (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹})) :
        Set (FractionRing A')))
    (G₁ G₂ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hG₁ : G₁ ⊆ N₁.chart) (hG₂ : G₂ ⊆ N₂.chart)
    (hGG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap A' (FractionRing A')) ∪
          {(algebraMap A' (FractionRing A') a)⁻¹}) N₁.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) N₂.chart))
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₁ '' G₁) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap A' (FractionRing A')) ∪
          {(algebraMap A' (FractionRing A') a)⁻¹}) N₁.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) N₂.chart))
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₂ '' G₂))
    (col₁ col₂ : List (FractionRing A)) (hC₁ : ∀ g ∈ col₁, g ∈ N₁.constants) (hC₂ : ∀ g ∈ col₂, g ∈ N₂.constants)
    (hcol₁ : Ideal.span {x : N₁.constants | (x : FractionRing A) ∈ col₁} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N₁ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N₁.chart G₁))
    (hcol₂ : Ideal.span {x : N₂.constants | (x : FractionRing A) ∈ col₂} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N₂.chart G₂)) :
    _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N₁.constants : Set (FractionRing A))) ∪ φ₂ '' (N₂.constants : Set (FractionRing A))))
        (φ₁ '' {g | g ∈ col₁})).restrictScalars A')
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N₁.constants : Set (FractionRing A))) ∪ φ₂ '' (N₂.constants : Set (FractionRing A))))
        (φ₂ '' {g | g ∈ col₂})).restrictScalars A') := by
  have ha0 : algebraMap A' (FractionRing A') a ≠ 0 := by
    intro h0
    apply ha
    have : a = 0 := (IsFractionRing.injective A' (FractionRing A')) (by rw [h0, map_zero])
    rw [this]; exact P'.zero_mem
  set α := algebraMap A' (FractionRing A') a with hαdef
  set S' := Algebra.adjoin A' ((φ₁ '' (N₁.constants : Set (FractionRing A))) ∪ φ₂ '' (N₂.constants : Set (FractionRing A))) with hS'
  have hα : α ∈ S' := Subalgebra.algebraMap_mem _ a
  have hmono : ∀ (Z : Set (FractionRing A')) (y : FractionRing A') (m m' : ℕ), m ≤ m' →
      α ^ m * y ∈ Submodule.span S' Z → α ^ m' * y ∈ Submodule.span S' Z := by
    intro Z y m m' hm hy
    have e : α ^ m' * y = (⟨α ^ (m' - m), Subalgebra.pow_mem _ hα _⟩ : S') • (α ^ m * y) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show α ^ m' * y = α ^ (m' - m) * (α ^ m * y)
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    rw [e]; exact Submodule.smul_mem _ _ hy
  have hTW := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_degreeZeroSubalgebra_adjoin_baseChange φ₁ φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {α⁻¹}) N₁ N₂ h₁ h₂
  have f1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_isLeafNode N₁ N₂ h₁ h₂ G₁ G₂ hG₂ col₁ col₂ hC₁ hcol₁ hcol₂ φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₂) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_single_zero φ₁)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_single_zero φ₂) _ _ (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_mem_baseChangeSubalgebra φ₁ _ N₁.chart x hx))) hTW hTS
    (fun c hc => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, hc, rfl⟩))) hGG
  have f2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.span_columns_eq_of_isLeafNode N₂ N₁ h₂ h₁ G₂ G₁ hG₁ col₂ col₁ hC₂ hcol₂ hcol₁ φ₂ φ₁ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₂) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap φ₁) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_single_zero φ₂)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_single_zero φ₁) _ _ (fun x hx => Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.laurentMap_mem_baseChangeSubalgebra φ₂ _ N₂.chart x hx))) hTW hTS
    (fun c hc => Algebra.subset_adjoin (Or.inl (Or.inl ⟨c, hc, rfl⟩))) hGG.symm
  have b1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_list (fun c m => α ^ m * φ₁ c ∈ Submodule.span S' (φ₂ '' {g | g ∈ col₂}))
    (fun c m m' hm h => hmono _ _ m m' hm h) col₁
    (fun c hc => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mul_mem_span_adjoin hkA' a ha0 _ _ _ _ (f1 c hc))
  have b2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_uniform_bound_list (fun c m => α ^ m * φ₂ c ∈ Submodule.span S' (φ₁ '' {g | g ∈ col₁}))
    (fun c m m' hm h => hmono _ _ m m' hm h) col₂
    (fun c hc => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mul_mem_span_adjoin hkA' a ha0 _ _ _ _ (f2 c hc))
  refine b1.elim fun M₁ hM₁ => b2.elim fun M₂ hM₂ => ?_
  refine ⟨a ^ (M₁ + M₂), fun h => ha (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h), ?_, ?_⟩
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx ⊢
    rw [Algebra.smul_def, map_pow]
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mul_mem_span_of_mul_mem_span S' _ _ _ (fun y hy => ?_) x hx
    refine hy.elim fun c hc => ?_
    rw [← hc.2]
    exact hmono _ _ M₁ _ (Nat.le_add_right _ _) (hM₁ c hc.1)
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx ⊢
    rw [Algebra.smul_def, map_pow]
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mul_mem_span_of_mul_mem_span S' _ _ _ (fun y hy => ?_) x hx
    refine hy.elim fun c hc => ?_
    rw [← hc.2]
    exact hmono _ _ M₂ _ (Nat.le_add_left _ _) (hM₂ c hc.1)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ColumnCanonicity
