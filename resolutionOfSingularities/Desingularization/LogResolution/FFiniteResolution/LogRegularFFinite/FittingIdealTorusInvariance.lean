import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FittingIdealPresentationIndependence
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.WeightedHomogeneousJacobian
open MvPolynomial Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

private theorem pow_mem_component {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc ((n : ℤ) • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    rw [pow_succ]
    have h := G.mul _ _ _ _ ih hx
    have e : ((n + 1 : ℕ) : ℤ) • l = (n : ℤ) • l + l := by push_cast; rw [add_smul, one_smul]
    rw [e]; exact h

private theorem prod_mem_component {ι : Type*} (s : Finset ι) (f : ι → K) (l : ι → Fin j → ℤ)
    (h : ∀ i ∈ s, f i ∈ G.pc (l i)) : ∏ i ∈ s, f i ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem det_mem_component {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (a b : Fin n → Fin j → ℤ)
    (h : ∀ r c, M r c ∈ G.pc (a r - b c)) : M.det ∈ G.pc (∑ r, a r - ∑ c, b c) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have h1 := prod_mem_component G Finset.univ (fun i => M (σ i) i) (fun i => a (σ i) - b i) (fun i _ => h _ _)
  have e : ∑ i, (a (σ i) - b i) = ∑ r, a r - ∑ c, b c := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ a]
  rw [e] at h1; exact h1

private theorem eq_zero_of_sum_eq_zero_of_mem_component (F : Finset (Fin j → ℤ)) (f : (Fin j → ℤ) → K) (hf : ∀ m ∈ F, f m ∈ G.pc m)
    (hs : ∑ m ∈ F, f m = 0) : ∀ m ∈ F, f m = 0 := by
  classical
  intro m hm
  have hd := G.indep m
  have e : f m = -∑ m' ∈ F.erase m, f m' := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase F f hm, hs]
  refine (Submodule.disjoint_def.1 hd) (f m) (hf m hm) ?_
  rw [e]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m' hm' => ?_)
  exact Submodule.mem_iSup_of_mem m' (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hm')
    (hf m' (Finset.mem_of_mem_erase hm')))

variable {q : ℕ} (w : Fin q → Fin j → ℤ)

def weight (d : Fin q →₀ ℕ) : Fin j → ℤ := ∑ i, (d i : ℤ) • w i

private theorem weight_add (d d' : Fin q →₀ ℕ) : weight w (d + d') = weight w d + weight w d' := by
  simp only [weight, Finsupp.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]

private theorem weight_single (i : Fin q) : weight w (Finsupp.single i 1) = w i := by
  classical
  unfold weight
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ i) h

def IsWeightedHomogeneous (m : Fin j → ℤ) (f : MvPolynomial (Fin q) k) : Prop := ∀ d ∈ f.support, weight w d = m

variable {G}

private theorem aeval_mem_component_of_isWeightedHomogeneous {θ : Fin q → K} (hθ : ∀ i, θ i ∈ G.pc (w i)) {m : Fin j → ℤ}
    {f : MvPolynomial (Fin q) k} (hf : IsWeightedHomogeneous w m f) : aeval θ f ∈ G.pc m := by
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h1 := prod_mem_component G Finset.univ (fun i => θ i ^ d i) (fun i => (d i : ℤ) • w i)
    (fun i _ => pow_mem_component G (hθ i) (d i))
  have e : ∑ i, (d i : ℤ) • w i = m := hf d hd
  rw [e] at h1; exact h1

private theorem isWeightedHomogeneous_pderiv {m : Fin j → ℤ} {f : MvPolynomial (Fin q) k} (hf : IsWeightedHomogeneous w m f) (i : Fin q) :
    IsWeightedHomogeneous w (m - w i) (pderiv i f) := by
  intro d hd
  rw [mem_support_iff, coeff_pderiv] at hd
  have h1 : coeff (d + Finsupp.single i 1) f ≠ 0 := left_ne_zero_of_mul hd
  have h2 := hf _ (mem_support_iff.2 h1)
  rw [weight_add, weight_single] at h2
  rw [← h2, add_sub_cancel_right]

private theorem isWeightedHomogeneous_coeffDeriv {m : Fin j → ℤ} {f : MvPolynomial (Fin q) k} (hf : IsWeightedHomogeneous w m f) (δ : Derivation ℤ k k) :
    IsWeightedHomogeneous w m (coeffDeriv δ f) := by
  intro d hd
  rw [mem_support_iff, JacobianCriterion.coeff_coeffDeriv] at hd
  refine hf d (mem_support_iff.2 fun h0 => hd ?_)
  rw [h0, map_zero]

noncomputable def weightedHomogeneousComponent (m : Fin j → ℤ) (g : MvPolynomial (Fin q) k) : MvPolynomial (Fin q) k :=
  ∑ d ∈ g.support.filter (fun d => weight w d = m), monomial d (coeff d g)

private theorem isWeightedHomogeneous_weightedHomogeneousComponent (m : Fin j → ℤ) (g : MvPolynomial (Fin q) k) : IsWeightedHomogeneous w m (weightedHomogeneousComponent w m g) := by
  classical
  intro d hd
  have h1 := MvPolynomial.support_sum hd
  rw [Finset.mem_biUnion] at h1
  obtain ⟨d', hd', hd2⟩ := h1
  have h3 := MvPolynomial.support_monomial_subset hd2
  rw [Finset.mem_singleton] at h3
  rw [h3]
  exact (Finset.mem_filter.1 hd').2

private theorem sum_weightedHomogeneousComponent (g : MvPolynomial (Fin q) k) :
    ∑ m ∈ g.support.image (weight w), weightedHomogeneousComponent w m g = g := by
  classical
  unfold weightedHomogeneousComponent
  rw [Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem _ hd)]
  exact g.support_sum_monomial_coeff

private theorem aeval_weightedHomogeneousComponent_eq_zero {θ : Fin q → K} (hθ : ∀ i, θ i ∈ G.pc (w i)) {g : MvPolynomial (Fin q) k}
    (hg : aeval θ g = 0) (m : Fin j → ℤ) : aeval θ (weightedHomogeneousComponent w m g) = 0 := by
  classical
  by_cases hm : m ∈ g.support.image (weight w)
  · refine eq_zero_of_sum_eq_zero_of_mem_component G _ (fun m => aeval θ (weightedHomogeneousComponent w m g)) (fun m _ => aeval_mem_component_of_isWeightedHomogeneous w hθ (isWeightedHomogeneous_weightedHomogeneousComponent w m g)) ?_ m hm
    rw [← map_sum, sum_weightedHomogeneousComponent, hg]
  · have : weightedHomogeneousComponent w m g = 0 := by
      unfold weightedHomogeneousComponent
      refine Finset.sum_eq_zero fun d hd => ?_
      exact absurd (Finset.mem_image.2 ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2⟩) hm
    rw [this, map_zero]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ} (δ : Fin e → Derivation ℤ k k)

private theorem jacobianRow_zero {q : ℕ} (θ : Fin q → K) : JacobianCriterion.jacobianRow δ θ (0 : MvPolynomial (Fin q) k) = 0 := by
  funext c; cases c <;> simp [JacobianCriterion.jacobianRow, coeffDeriv]

private theorem jacobianRow_sum {q : ℕ} (θ : Fin q → K) {α : Type*} (s : Finset α) (f : α → MvPolynomial (Fin q) k) :
    JacobianCriterion.jacobianRow δ θ (∑ a ∈ s, f a) = ∑ a ∈ s, JacobianCriterion.jacobianRow δ θ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jacobianRow_zero δ θ
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, JacobianCriterion.jacobianRow_add, ih]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) {e : ℕ}
  (δ : Fin e → Derivation ℤ k k)

def columnWeight {q : ℕ} (w : Fin q → Fin j → ℤ) : Fin q ⊕ Fin e → Fin j → ℤ
  | Sum.inl i => w i
  | Sum.inr _ => 0

theorem jacobianMinors_subset_span_homogeneous {q : ℕ} {θ : Fin q → K} (w : Fin q → Fin j → ℤ) (hθ : ∀ i, θ i ∈ G.pc (w i)) (D : ℕ) :
    jacobianMinors δ θ D ⊆ Submodule.span k (jacobianMinors δ θ D ∩ {x | ∃ l, x ∈ G.pc l}) := by
  classical
  rintro x ⟨g, C, hg, hC, rfl⟩
  let I : Fin (q + e - D) → Finset (Fin j → ℤ) := fun r => (g r).support.image (weight w)
  let rw' : Fin (q + e - D) → (Fin j → ℤ) → Fin (q + e - D) → K := fun r m c => JacobianCriterion.jacobianRow δ θ (weightedHomogeneousComponent w m (g r)) (C c)
  have hM : (jacobianAt δ θ g).submatrix id C = fun r => ∑ m ∈ I r, rw' r m := by
    funext r c
    rw [Finset.sum_apply, Matrix.submatrix_apply, id, JacobianCriterion.jacobianAt_apply]
    conv_lhs => rw [← sum_weightedHomogeneousComponent w (g r)]
    rw [jacobianRow_sum, Finset.sum_apply]
  have hdet : ((jacobianAt δ θ g).submatrix id C).det =
      ∑ ρ ∈ Fintype.piFinset I, Matrix.det (fun r => rw' r (ρ r)) := by
    rw [hM]
    exact (Matrix.detRowAlternating : (Fin (q + e - D) → K) [⋀^Fin (q + e - D)]→ₗ[K] K).toMultilinearMap.map_sum_finset rw' I
  rw [hdet]
  refine Submodule.sum_mem _ fun ρ _ => Submodule.subset_span ⟨?_, ?_⟩
  · refine ⟨fun r => weightedHomogeneousComponent w (ρ r) (g r), C, fun r => aeval_weightedHomogeneousComponent_eq_zero w hθ (hg r) (ρ r), hC, ?_⟩
    congr 1
    funext r c
    rw [Matrix.submatrix_apply, id, JacobianCriterion.jacobianAt_apply]
  · refine ⟨_, det_mem_component G _ ρ (fun c => columnWeight w (C c)) fun r c => ?_⟩
    show JacobianCriterion.jacobianRow δ θ (weightedHomogeneousComponent w (ρ r) (g r)) (C c) ∈ G.pc (ρ r - columnWeight w (C c))
    cases hc : C c with
    | inl i => exact aeval_mem_component_of_isWeightedHomogeneous w hθ (isWeightedHomogeneous_pderiv w (isWeightedHomogeneous_weightedHomogeneousComponent w (ρ r) (g r)) i)
    | inr m =>
      show aeval θ (coeffDeriv (δ m) (weightedHomogeneousComponent w (ρ r) (g r))) ∈ G.pc (ρ r - 0)
      rw [sub_zero]; exact aeval_mem_component_of_isWeightedHomogeneous w hθ (isWeightedHomogeneous_coeffDeriv w (isWeightedHomogeneous_weightedHomogeneousComponent w (ρ r) (g r)) (δ m))

theorem exists_homogeneous_generators {A : Subalgebra k K} (hA : A.FG) (hGA : G.IsGradedSubalgebra A) :
    ∃ (q : ℕ) (θ : Fin q → K) (w : Fin q → Fin j → ℤ), (∀ i, θ i ∈ G.pc (w i)) ∧
      Algebra.adjoin k (Set.range θ) = A := by
  classical
  let H : Set K := {x | x ∈ A ∧ ∃ l, x ∈ G.pc l}
  have hAH : ∀ a ∈ A, a ∈ Submodule.span k H := by
    intro a ha
    have h1 : a ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hGA ha
    have h2 : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤ Submodule.span k H :=
      iSup_le fun l x hx => Submodule.subset_span ⟨hx.2, l, hx.1⟩
    exact h2 h1
  obtain ⟨s, hs⟩ := hA
  have hT : ∀ a ∈ s, ∃ T : Finset K, (↑T : Set K) ⊆ H ∧ a ∈ Submodule.span k (↑T : Set K) := fun a ha =>
    Submodule.mem_span_finite_of_mem_span (hAH a (hs ▸ Algebra.subset_adjoin ha))
  choose! T hTH haT using hT
  let U : Finset K := s.biUnion T
  have hUH : (↑U : Set K) ⊆ H := by
    intro x hx
    obtain ⟨a, ha, hx'⟩ := Finset.mem_biUnion.1 hx
    exact hTH a ha hx'
  let θ : Fin U.card → K := fun i => (U.equivFin.symm i : K)
  have hθH : ∀ i, θ i ∈ H := fun i => hUH (U.equivFin.symm i).2
  choose w hw using fun i => (hθH i).2
  refine ⟨U.card, θ, w, hw, le_antisymm ?_ ?_⟩
  · exact Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (hθH i).1)
  · rw [← hs]
    refine Algebra.adjoin_le fun a ha => ?_
    have h1 : (↑(T a) : Set K) ⊆ Set.range θ := by
      intro x hx
      have hxU : x ∈ U := Finset.mem_biUnion.2 ⟨a, ha, hx⟩
      exact ⟨U.equivFin ⟨x, hxU⟩, by simp [θ]⟩
    exact Algebra.span_le_adjoin k _ (Submodule.span_mono h1 (haT a ha))

end

theorem fittingIdealTorusInvariant (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : NullCubeLocalization.FittingIdealTorusInvariant k := by
  intro K _ _ e s δ D hG j F A hA hGA _
  obtain ⟨q, θ, w, hθ, hAθ⟩ := exists_homogeneous_generators F.G hA.1 hGA
  have hc : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) := hAθ ▸ hA
  refine ⟨jacobianMinors δ θ D ∩ {x | ∃ l, x ∈ F.G.pc l}, ?_, fun x hx => hx.2, ?_⟩
  · rintro x ⟨hx, -⟩
    obtain ⟨g, C, -, -, rfl⟩ := hx
    rw [← hAθ, Matrix.det_apply]
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem (Subalgebra.prod_mem _ fun i _ => ?_) _
    rw [Matrix.submatrix_apply, id, JacobianCriterion.jacobianAt_apply]
    exact JacobianCriterion.jacobianRow_mem δ (Algebra.adjoin k (Set.range θ)) (θ := θ) (fun i => Algebra.subset_adjoin ⟨i, rfl⟩) _ _
  · intro R hR
    have hR' : R ∈ spec (Algebra.adjoin k (Set.range θ)) := hAθ ▸ hR
    have hsub : spanIn R (jacobianMinors δ θ D) ⊆ spanIn R (jacobianMinors δ θ D ∩ {x | ∃ l, x ∈ F.G.pc l}) := by
      unfold spanIn
      intro y hy
      have h1 : Submodule.span R (jacobianMinors δ θ D) ≤ Submodule.span R (jacobianMinors δ θ D ∩ {x | ∃ l, x ∈ F.G.pc l}) := by
        rw [Submodule.span_le]
        intro z hz
        exact Submodule.span_le_restrictScalars k R _ (jacobianMinors_subset_span_homogeneous F.G δ w hθ D hz)
      exact h1 hy
    apply Set.Subset.antisymm
    · unfold jacobianIdeal
      intro y hy
      apply hsub
      unfold spanIn at hy ⊢
      have h1 : Submodule.span R {x | ∃ (q' : ℕ) (θ' : Fin q' → K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ')) ∧
          R ∈ spec (Algebra.adjoin k (Set.range θ')) ∧ x ∈ jacobianMinors δ θ' D} ≤ Submodule.span R (jacobianMinors δ θ D) := by
        rw [Submodule.span_le]
        rintro x ⟨q', θ', hc', hR2, hx⟩
        exact FittingIdealLocalization.fittingIdealIndependentOfPresentation k K e s δ D hG q q' θ θ' hc hc' R hR' hR2 hx
      exact h1 hy
    · unfold jacobianIdeal spanIn
      refine Submodule.span_mono ?_
      rintro x ⟨hx, -⟩
      exact ⟨q, θ, hc, hR', hx⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.WeightedHomogeneousJacobian
