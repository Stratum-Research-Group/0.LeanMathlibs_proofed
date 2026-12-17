import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CharacterLattice
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinImageAndCharacterTerms (i : K →ₐ[k] K') (A₀ : Subalgebra vk.integer K) {Λ : Type} (χ : Λ → K') (Q : Set (k × Λ)) : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer (i '' (A₀ : Set K) ∪ term χ '' Q)

theorem map_mem_adjoinImageAndCharacterTerms (i : K →ₐ[k] K') {A₀ : Subalgebra vk.integer K} {Λ : Type} (χ : Λ → K') (Q : Set (k × Λ)) {a : K}
    (ha : a ∈ A₀) : i a ∈ adjoinImageAndCharacterTerms i A₀ χ Q := Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem term_mem_adjoinImageAndCharacterTerms (i : K →ₐ[k] K') (A₀ : Subalgebra vk.integer K) {Λ : Type} (χ : Λ → K') {Q : Set (k × Λ)} {x : k × Λ}
    (hx : x ∈ Q) : term χ x ∈ adjoinImageAndCharacterTerms i A₀ χ Q := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem apply_sum_nsmul_eq_prod_pow {Λ : Type} [AddCommGroup Λ] {χ : Λ → K'} (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y) {ι : Type*}
    (S : Finset ι) (n : ι → ℕ) (f : ι → Λ) : χ (∑ g ∈ S, n g • f g) = ∏ g ∈ S, χ (f g) ^ n g := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hm, ih, character_nsmul h0 hm]

theorem adjoinImageAndCharacterTerms_fg (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (i : K →ₐ[k] K') {A₀ : Subalgebra vk.integer K} {Λ : Type} [AddCommGroup Λ] {χ : Λ → K'}
    {Q : Set (k × Λ)} {a₀ : k × Λ}
    (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y) (hA : A₀.FG) (hS : IsSplitWithFreeConstants vk Q a₀) : (adjoinImageAndCharacterTerms i A₀ χ Q).FG := by
  classical
  obtain ⟨G₀, hG₀⟩ := hA
  obtain ⟨G, hGQ, hQG⟩ := exists_finset_generating_of_isSplitWithFreeConstants hM1 hS
  rw [Subalgebra.fg_def]
  refine ⟨i '' (G₀ : Set K) ∪ term χ '' (G : Set (k × Λ)), ((G₀.finite_toSet.image _).union (G.finite_toSet.image _)),
    le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_mono
    apply Set.union_subset_union
    · exact Set.image_mono (fun x hx => hG₀ ▸ Algebra.subset_adjoin hx)
    · exact Set.image_mono (fun x hx => hGQ x hx)
  · apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [← hG₀] at ha
      have : i a ∈ (Algebra.adjoin vk.integer (G₀ : Set K)).map (i.restrictScalars vk.integer) := ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin] at this
      exact Algebra.adjoin_mono Set.subset_union_left this
    · obtain ⟨n, c, hc, h1, h2⟩ := hQG x hx
      have e : term χ x = algebraMap k K' c * ∏ g ∈ G, term χ g ^ n g := by
        unfold term
        rw [h1, h2, apply_sum_nsmul_eq_prod_pow h0 hm, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun g _ => ?_
        rw [map_pow, mul_pow]
      have hg' : ∀ g ∈ G, term χ g ∈ Algebra.adjoin vk.integer (i '' (G₀ : Set K) ∪ term χ '' (G : Set (k × Λ))) :=
        fun g hg => Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
      rw [SetLike.mem_coe, e]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (⟨c, hc⟩ : vk.integer))
        (Subalgebra.prod_mem _ fun g hg => Subalgebra.pow_mem _ (hg' g hg) _)

theorem isUnramifiedOver_adjoinImageAndCharacterTerms (i : K →ₐ[k] K') {Λ₀ Λ : Type} (χ₀ : Λ₀ → K) (Q₀ : Set (k × Λ₀)) (χ : Λ → K') (Q : Set (k × Λ)) {d : ℕ}
    (W : Fin d → K) (A₀ : Subalgebra vk.integer K) (hU : IsUnramifiedOver (monomialSubalgebra vk χ₀ Q₀ W) A₀) (hχ : ∀ x ∈ Q₀, ∃ y ∈ Q, i (term χ₀ x) = term χ y) :
    IsUnramifiedOver (monomialSubalgebra vk χ Q (fun l => i (W l))) (adjoinImageAndCharacterTerms i A₀ χ Q) := by
  obtain ⟨h₀, hfu⟩ := hU
  have hPA : monomialSubalgebra vk χ Q (fun l => i (W l)) ≤ adjoinImageAndCharacterTerms i A₀ χ Q := by
    apply Algebra.adjoin_le
    rintro _ (⟨x, hx, rfl⟩ | ⟨l, rfl⟩)
    · exact term_mem_adjoinImageAndCharacterTerms i A₀ χ hx
    · exact map_mem_adjoinImageAndCharacterTerms i χ Q (h₀ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)))
  have hP : ∀ p ∈ monomialSubalgebra vk χ₀ Q₀ W, i p ∈ monomialSubalgebra vk χ Q (fun l => i (W l)) := by
    intro p hp
    have : i p ∈ (monomialSubalgebra vk χ₀ Q₀ W).map (i.restrictScalars vk.integer) := ⟨p, hp, rfl⟩
    unfold monomialSubalgebra at this
    rw [AlgHom.map_adjoin] at this
    refine Algebra.adjoin_le ?_ this
    rintro _ ⟨z, (⟨x, hx, rfl⟩ | ⟨l, rfl⟩), rfl⟩
    · obtain ⟨y, hy, e⟩ := hχ x hx
      show i (term χ₀ x) ∈ _
      rw [e]; exact Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  let m : monomialSubalgebra vk χ₀ Q₀ W →+* monomialSubalgebra vk χ Q (fun l => i (W l)) :=
    { toFun := fun p => ⟨i p, hP p p.2⟩, map_one' := Subtype.ext (map_one i),
      map_mul' := fun _ _ => Subtype.ext (map_mul i _ _), map_zero' := Subtype.ext (map_zero i),
      map_add' := fun _ _ => Subtype.ext (map_add i _ _) }
  let β : A₀ →+* adjoinImageAndCharacterTerms i A₀ χ Q :=
    { toFun := fun a => ⟨i a, map_mem_adjoinImageAndCharacterTerms i χ Q a.2⟩, map_one' := Subtype.ext (map_one i),
      map_mul' := fun _ _ => Subtype.ext (map_mul i _ _), map_zero' := Subtype.ext (map_zero i),
      map_add' := fun _ _ => Subtype.ext (map_add i _ _) }
  refine ⟨hPA, CarrierBaseChange.formallyUnramified_of_comp_eq (Subalgebra.inclusion h₀).toRingHom (Subalgebra.inclusion hPA).toRingHom m β
    (RingHom.ext fun _ => rfl) hfu ?_⟩
  intro T hb hr
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hb ⟨a, ha⟩
    · exact hr ⟨term χ z, Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)⟩
  | algebraMap r => exact hr (algebraMap vk.integer _ r)
  | add y z _ _ hy hz => exact T.add_mem hy hz
  | mul y z _ _ hy hz => exact T.mul_mem hy hz

theorem isIndependentCharacterSystem_of_injective_map (i : K →ₐ[k] K') {Λ₀ Λ : Type} [AddCommGroup Λ₀] [AddCommGroup Λ] (χ₀ : Λ₀ → K)
    (χ : Λ → K') (e : Λ₀ →+ Λ) (he : Function.Injective e) (hχ : ∀ x, i (χ₀ x) = χ (e x)) {d : ℕ}
    (W : Fin d → K) (hc : IsIndependentCharacterSystem vk χ (fun l => i (W l))) : IsIndependentCharacterSystem vk χ₀ W := by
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

theorem isFractionSubalgebra_of_adjoin_eq_top (i : K →ₐ[k] K') (μ : K') (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (B : Subalgebra vk.integer K') (A₀ : Subalgebra vk.integer K) (hA₀ : IsFractionSubalgebra A₀) (hAB : ∀ a ∈ A₀, i a ∈ B) {t : K'} (ht : t ∈ B)
    {h : K} (hμ : t = i h * μ) (ht0 : t ≠ 0) : IsFractionSubalgebra B := by
  have hSubsetFractionField : ∀ x ∈ B, x ∈ fractionIntermediateField B := fun x hx => ⟨x, hx, 1, B.one_mem, one_ne_zero, (div_one x).symm⟩
  have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤ fractionIntermediateField B := by
    rw [IntermediateField.adjoin_le_iff]
    have hiF : ∀ y, i y ∈ fractionIntermediateField B := by
      intro y
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA₀ y
      rw [map_div₀]
      exact div_mem (hSubsetFractionField _ (hAB a ha)) (hSubsetFractionField _ (hAB b hb))
    rintro _ (⟨y, rfl⟩ | hy)
    · exact hiF y
    · rw [Set.mem_singleton_iff.1 hy]
      have hh : i h ≠ 0 := by rintro e; rw [e, zero_mul] at hμ; exact ht0 hμ
      have : μ = t / i h := by rw [hμ]; field_simp
      rw [this]; exact div_mem (hSubsetFractionField _ ht) (hiF h)
  intro x
  exact hle (htop ▸ IntermediateField.mem_top)

theorem isWeightInvariant_adjoin_of_isWeightHomogeneous (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (S : Set K') (hS : ∀ f ∈ S, IsWeightHomogeneous i μ f) :
    IsWeightInvariant i μ (Algebra.adjoin vk.integer S) := by
  intro f hf
  set H := {g | g ∈ Algebra.adjoin vk.integer S ∧ IsWeightHomogeneous i μ g}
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
    exact Submodule.span_mono hHH (Submodule.span_mul_span vk.integer H H ▸ Submodule.mul_mem_mul hy hz)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
