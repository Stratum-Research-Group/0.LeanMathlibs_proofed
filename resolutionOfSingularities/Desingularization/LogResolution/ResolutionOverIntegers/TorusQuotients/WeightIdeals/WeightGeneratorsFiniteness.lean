import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension LaurentPolynomial
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_finset_homogeneous_adjoin_eq (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {E : Subalgebra k K'} (hinv : IsWeightInvariant i μ E)
    (hfg : E.FG) : ∃ H : Finset K', (∀ x ∈ H, x ∈ E ∧ ∃ η : K, ∃ m : ℤ, x = i η * μ ^ m) ∧
      Algebra.adjoin k (H : Set K') = E := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have hTE : ∀ t ∈ T, t ∈ E := fun t ht => hT ▸ Algebra.subset_adjoin ht
  choose φ hφ hφE using fun t : T => exists_laurentEval_eq_and_single_mem i μ hμ hinv (hTE t.1 t.2)
  let H : Finset K' := Finset.univ.biUnion fun t : T =>
    (φ t).coeff.support.image fun m => laurentEval i μ hμ (AddMonoidAlgebra.single m ((φ t).coeff m))
  refine ⟨H, fun x hx => ?_, le_antisymm (Algebra.adjoin_le fun x hx => ?_) ?_⟩
  · obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨hφE t m, _, m, laurentEval_single _ _ _ _ _⟩
  · obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact hφE t m
  · rw [← hT]
    refine Algebra.adjoin_le fun t ht => ?_
    have e := hφ ⟨t, ht⟩
    simp only at e
    rw [SetLike.mem_coe, ← e, laurentEval_eq_sum_single]
    refine Subalgebra.sum_mem _ fun m hm => Algebra.subset_adjoin ?_
    exact Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩

variable {ι : Type*} [Fintype ι]

theorem exists_eq_map_mul_pow_of_mem_weightGenerators (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (M : ℕ) (c : K) (l : ℤ) {z : K'}
    (hz : z ∈ weightGenerators h d (μ ^ M * i c) M l) : ∃ g, z = i g * μ ^ l := by
  obtain ⟨r, -, hdvd, rfl⟩ := hz
  have he := Int.mul_ediv_cancel' hdvd
  set e := (l - ∑ t, (r t : ℤ) * d t) / M
  refine ⟨c ^ e * ∏ t, η t ^ r t, ?_⟩
  rw [prod_pow_eq_map_prod_mul_pow i hμ hh r, mul_zpow, ← zpow_natCast μ M, ← zpow_mul, map_mul, map_zpow₀]
  have hl : l = (M : ℤ) * e + ∑ t, (r t : ℤ) * d t := by omega
  rw [hl, zpow_add₀ hμ]
  ring

theorem weightGenerators_subset {h : ι → K'} {d : ι → ℤ} {E : Subalgebra k K'} (hE : ∀ t, h t ∈ E) {u : K'}
    (hu : IsUnitIn E u) (M : ℕ) (l : ℤ) : weightGenerators h d u M l ⊆ E := by
  rintro z ⟨r, -, -, rfl⟩
  exact E.mul_mem (zpow_mem_of_isUnitIn hu _) (Subalgebra.prod_mem _ fun t _ => E.pow_mem (hE t) _)

theorem mem_of_mem_span_of_subset {B : Subalgebra k K'} {S : Set K'} (hS : S ⊆ B) {x : K'}
    (hx : x ∈ Submodule.span B S) : x ∈ B := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact B.zero_mem
  | add x y _ _ a b => exact B.add_mem a b
  | smul b x _ a => rw [Subalgebra.smul_def]; exact B.mul_mem b.2 a

theorem weightZeroRatio_eq (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (M : ℕ) (c : K) (t : ι) :
    weightZeroRatio h d (μ ^ M * i c) M t = i (η t ^ M * c ^ (-d t)) := by
  simp only [weightZeroRatio]; rw [hh t]; exact pow_mul_zpow_eq_map i hμ _ _ _ _

theorem weightZeroRatio_mem {h : ι → K'} {d : ι → ℤ} {E : Subalgebra k K'} (hE : ∀ t, h t ∈ E) {u : K'}
    (hu : IsUnitIn E u) (M : ℕ) (t : ι) : weightZeroRatio h d u M t ∈ E :=
  E.mul_mem (E.pow_mem (hE t) _) (zpow_mem_of_isUnitIn hu _)

theorem fg_comap (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : IsTranscendentalOverImage i μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {E : Subalgebra k K'} (hE : Algebra.adjoin k (Set.range h) = E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : IsUnitIn E (μ ^ M * i c)) : (E.comap i).FG := by
  have hhE : ∀ t, h t ∈ E := fun t => hE ▸ Algebra.subset_adjoin ⟨t, rfl⟩
  let S : Set K' := weightGenerators h d (μ ^ M * i c) M 0 ∪ Set.range (weightZeroRatio h d (μ ^ M * i c) M)
  have hSr : S ⊆ Set.range i := by
    rintro z (hz | ⟨t, rfl⟩)
    · obtain ⟨g, rfl⟩ := exists_eq_map_mul_pow_of_mem_weightGenerators i hμ hh M c 0 hz
      exact ⟨g, by simp⟩
    · exact ⟨_, (weightZeroRatio_eq i hμ hh M c t).symm⟩
  have hSE : S ⊆ E := by
    rintro z (hz | ⟨t, rfl⟩)
    · exact weightGenerators_subset hhE hu M 0 hz
    · exact weightZeroRatio_mem hhE hu M t
  rw [Subalgebra.fg_def]
  refine ⟨i ⁻¹' S, ((weightGenerators_finite _ _ _ _ _).union (Set.finite_range _)).preimage i.injective.injOn,
    le_antisymm (Algebra.adjoin_le fun x hx => hSE hx) ?_⟩
  intro x hx
  have hx' : i x ∈ E := hx
  have h1 : i x * μ ^ (0 : ℤ) ∈ Algebra.adjoin k (Set.range h) := by
    rw [hE, zpow_zero, mul_one]; exact hx'
  have h2 := mem_span_weightGenerators i μ hμ ht hh hM hu.2.1 0 x h1 (Algebra.adjoin k S)
    (fun t => Algebra.subset_adjoin (Or.inr ⟨t, rfl⟩))
  rw [zpow_zero, mul_one] at h2
  have h3 : i x ∈ Algebra.adjoin k S :=
    mem_of_mem_span_of_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) h2
  rw [← Set.image_preimage_eq_of_subset hSr, ← AlgHom.map_adjoin] at h3
  obtain ⟨x', hx'', hxx⟩ := Subalgebra.mem_map.1 h3
  rw [← i.injective hxx]
  exact hx''

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization
