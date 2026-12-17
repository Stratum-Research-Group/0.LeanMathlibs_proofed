import Desingularization.SemistableReduction.SeriesFamilies.ChiMultiples
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinMapCharacters (i : K →ₐ[k] K') (A₀ : Subalgebra k K) {Λ : Type} (χ : Λ → K') (Q : Set Λ) : Subalgebra k K' :=
  Algebra.adjoin k (i '' (A₀ : Set K) ∪ χ '' Q)

theorem map_mem_adjoinMapCharacters (i : K →ₐ[k] K') {A₀ : Subalgebra k K} {Λ : Type} (χ : Λ → K') (Q : Set Λ) {a : K}
    (ha : a ∈ A₀) : i a ∈ adjoinMapCharacters i A₀ χ Q := Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem character_mem_adjoinMapCharacters (i : K →ₐ[k] K') (A₀ : Subalgebra k K) {Λ : Type} (χ : Λ → K') {Q : Set Λ} {x : Λ}
    (hx : x ∈ Q) : χ x ∈ adjoinMapCharacters i A₀ χ Q := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem adjoinMapCharacters_fg (i : K →ₐ[k] K') {A₀ : Subalgebra k K} {Λ : Type} [AddCommGroup Λ] {χ : Λ → K'} {Q : Set Λ} {a₀ : Λ}
    (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y) (hA : A₀.FG) (hS : IsSplitWithOrderUnit Q a₀) : (adjoinMapCharacters i A₀ χ Q).FG := by
  obtain ⟨G₀, hG₀⟩ := hA
  obtain ⟨G, hGf, hGQ, hQG⟩ := exists_finite_subset_closure_of_isSplitWithOrderUnit hS
  rw [Subalgebra.fg_def]
  refine ⟨i '' (G₀ : Set K) ∪ χ '' G, ((G₀.finite_toSet.image _).union (hGf.image _)), le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_mono
    apply Set.union_subset_union
    · exact Set.image_mono (fun x hx => hG₀ ▸ Algebra.subset_adjoin hx)
    · exact Set.image_mono hGQ
  · apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [← hG₀] at ha
      have : i a ∈ (Algebra.adjoin k (G₀ : Set K)).map i := ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin] at this
      exact Algebra.adjoin_mono Set.subset_union_left this
    · exact chi_mem_of_mem_closure h0 hm (fun t ht => Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)) (hQG hx)

theorem isFormallyUnramifiedInclusion_adjoinMapCharacters (i : K →ₐ[k] K') {Λ₀ Λ : Type} (χ₀ : Λ₀ → K) (Q₀ : Set Λ₀) (χ : Λ → K') (Q : Set Λ) {d : ℕ}
    (W : Fin d → K) (A₀ : Subalgebra k K) (hU : IsFormallyUnramifiedInclusion (monoidSubalgebra k χ₀ Q₀ W) A₀) (hχ : ∀ x ∈ Q₀, ∃ y ∈ Q, i (χ₀ x) = χ y) :
    IsFormallyUnramifiedInclusion (monoidSubalgebra k χ Q (fun l => i (W l))) (adjoinMapCharacters i A₀ χ Q) := by
  obtain ⟨h₀, hfu⟩ := hU
  have hPA : monoidSubalgebra k χ Q (fun l => i (W l)) ≤ adjoinMapCharacters i A₀ χ Q := by
    apply Algebra.adjoin_le
    rintro _ (⟨x, hx, rfl⟩ | ⟨l, rfl⟩)
    · exact character_mem_adjoinMapCharacters i A₀ χ hx
    · exact map_mem_adjoinMapCharacters i χ Q (h₀ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)))
  have hP : ∀ p ∈ monoidSubalgebra k χ₀ Q₀ W, i p ∈ monoidSubalgebra k χ Q (fun l => i (W l)) := by
    intro p hp
    have : i p ∈ (monoidSubalgebra k χ₀ Q₀ W).map i := ⟨p, hp, rfl⟩
    unfold monoidSubalgebra at this
    rw [AlgHom.map_adjoin] at this
    refine Algebra.adjoin_le ?_ this
    rintro _ ⟨z, (⟨x, hx, rfl⟩ | ⟨l, rfl⟩), rfl⟩
    · obtain ⟨y, hy, e⟩ := hχ x hx
      rw [e]; exact Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  let m : monoidSubalgebra k χ₀ Q₀ W →+* monoidSubalgebra k χ Q (fun l => i (W l)) :=
    { toFun := fun p => ⟨i p, hP p p.2⟩, map_one' := Subtype.ext (map_one i),
      map_mul' := fun _ _ => Subtype.ext (map_mul i _ _), map_zero' := Subtype.ext (map_zero i),
      map_add' := fun _ _ => Subtype.ext (map_add i _ _) }
  let β : A₀ →+* adjoinMapCharacters i A₀ χ Q :=
    { toFun := fun a => ⟨i a, map_mem_adjoinMapCharacters i χ Q a.2⟩, map_one' := Subtype.ext (map_one i),
      map_mul' := fun _ _ => Subtype.ext (map_mul i _ _), map_zero' := Subtype.ext (map_zero i),
      map_add' := fun _ _ => Subtype.ext (map_add i _ _) }
  refine ⟨hPA, CarrierBaseChange.formallyUnramified_of_comp_eq_of_isGeneratedByImages (Subalgebra.inclusion h₀).toRingHom (Subalgebra.inclusion hPA).toRingHom m β
    (RingHom.ext fun _ => rfl) hfu ?_⟩
  intro T hb hr
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hb ⟨a, ha⟩
    · exact hr ⟨χ z, Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)⟩
  | algebraMap r => exact hr (algebraMap k _ r)
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | mul y z _ _ hy hz => exact T.mul_mem hy hz

theorem isCharacterSystem_of_injective (i : K →ₐ[k] K') {Λ₀ Λ : Type} [AddCommGroup Λ₀] [AddCommGroup Λ] (χ₀ : Λ₀ → K)
    (χ : Λ → K') (e : Λ₀ →+ Λ) (he : Function.Injective e) (hχ : ∀ x, i (χ₀ x) = χ (e x)) {d : ℕ}
    (W : Fin d → K) (hc : IsCharacterSystem k χ (fun l => i (W l))) : IsCharacterSystem k χ₀ W := by
  obtain ⟨h0, hm, hli⟩ := hc
  have hi : Function.Injective i := i.toRingHom.injective
  refine ⟨hi (by rw [hχ, map_zero, h0, map_one]), fun x y => hi (by rw [hχ, map_add, hm, map_mul, hχ, hχ]), ?_⟩
  have := hli.comp (fun t : Λ₀ × (Fin d →₀ ℕ) => (e t.1, t.2))
    (fun a b h => Prod.ext (he (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
  have key : (⇑i.toLinearMap ∘ fun t : Λ₀ × (Fin d →₀ ℕ) => χ₀ t.1 * t.2.prod fun j n => W j ^ n) =
      ((fun t : Λ × (Fin d →₀ ℕ) => χ t.1 * t.2.prod fun j n => (fun l => i (W l)) j ^ n) ∘
        fun t : Λ₀ × (Fin d →₀ ℕ) => (e t.1, t.2)) := by
    funext t
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, map_mul, Finsupp.prod, map_prod, map_pow, hχ]
  refine LinearIndependent.of_comp i.toLinearMap ?_
  rw [key]; exact this

theorem spansFractionField_of_adjoin_eq_top (i : K →ₐ[k] K') (μ : K') (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (B : Subalgebra k K') (A₀ : Subalgebra k K) (hA₀ : SpansFractionField A₀) (hAB : ∀ a ∈ A₀, i a ∈ B) {t : K'} (ht : t ∈ B)
    {h : K} (hμ : t = i h * μ) (ht0 : t ≠ 0) : SpansFractionField B := by
  have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤ IntermediateField.adjoin k (B : Set K') := by
    rw [IntermediateField.adjoin_le_iff]
    have hiF : ∀ y, i y ∈ IntermediateField.adjoin k (B : Set K') := by
      intro y
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA₀ y
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (hAB a ha)) (IntermediateField.subset_adjoin _ _ (hAB b hb))
    rintro _ (⟨y, rfl⟩ | hy)
    · exact hiF y
    · rw [Set.mem_singleton_iff.1 hy]
      have hh : i h ≠ 0 := by rintro e; rw [e, zero_mul] at hμ; exact ht0 hμ
      have : μ = t / i h := by rw [hμ]; field_simp
      rw [this]; exact div_mem (IntermediateField.subset_adjoin _ _ ht) (hiF h)
  intro x
  have hx : x ∈ IntermediateField.adjoin k (B : Set K') := hle (htop ▸ IntermediateField.mem_top)
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨r, hr, s, hs, rfl⟩ := hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isMuInvariant_adjoin (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (S : Set K') (hS : ∀ f ∈ S, IsMuHomogeneous i μ f) :
    IsMuInvariant i μ (Algebra.adjoin k S) := by
  intro f hf
  set H := {g | g ∈ Algebra.adjoin k S ∧ IsMuHomogeneous i μ g}
  have hHH : H * H ⊆ H := by
    rintro _ ⟨a, ⟨ha, l, g, rfl⟩, b, ⟨hb, l', g', rfl⟩, rfl⟩
    refine ⟨Subalgebra.mul_mem _ ha hb, l + l', g * g', ?_⟩
    rw [map_mul, zpow_add₀ hμ]; ring
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact Submodule.subset_span ⟨Algebra.subset_adjoin hy, hS y hy⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Subalgebra.one_mem _, 0, 1, by simp⟩)
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | mul y z _ _ hy hz =>
    exact Submodule.span_mono hHH (Submodule.span_mul_span k H H ▸ Submodule.mul_mem_mul hy hz)

end
end Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
