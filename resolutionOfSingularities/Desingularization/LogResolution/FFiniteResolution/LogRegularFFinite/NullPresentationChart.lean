import Mathlib
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullChartOfCharPrime
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCover
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullPresentationChart
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.CoefficientSubring Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.PowerSeriesRescaling Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.AdaptedLocalPresentation Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullChart.JacobianAndPBasis
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem exists_finite_subset_forall_of_isNoetherianRing {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) [IsNoetherianRing A]
    (J : Set K) (hJ : J ⊆ A) :
    ∃ T : Set K, T.Finite ∧ T ⊆ J ∧ ∀ P : K → Prop, P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ a ∈ A, ∀ x, P x → P (a * x)) → (∀ x ∈ T, P x) → ∀ x ∈ J, P x := by
  classical
  let S : Set A := Subtype.val ⁻¹' J
  obtain ⟨I₀, ⟨T₀, hT₀f, hT₀S, rfl⟩, hmax⟩ :=
    (set_has_maximal_iff_noetherian (R := A) (M := A)).2 inferInstance
      {I : Ideal A | ∃ T : Set A, T.Finite ∧ T ⊆ S ∧ I = Ideal.span T}
      ⟨⊥, ∅, Set.finite_empty, Set.empty_subset _, Ideal.span_empty.symm⟩
  have hS : ∀ s ∈ S, s ∈ Ideal.span T₀ := by
    intro s hs
    by_contra hn
    refine hmax (Ideal.span (insert s T₀)) ⟨insert s T₀, hT₀f.insert s, Set.insert_subset hs hT₀S, rfl⟩ ?_
    exact lt_of_le_of_ne (Ideal.span_mono (Set.subset_insert _ _))
      (fun h => hn (by rw [h]; exact Ideal.subset_span (Set.mem_insert _ _)))
  refine ⟨Subtype.val '' T₀, hT₀f.image _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact hT₀S ht
  · intro P h0 hadd hmul hT x hx
    have key : ∀ a ∈ Ideal.span T₀, P (a : K) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem y hy => exact hT _ ⟨y, hy, rfl⟩
      | zero => exact h0
      | add y z _ _ hy hz => exact hadd _ _ hy hz
      | smul c y _ hy => exact hmul c c.2 _ hy
    exact key ⟨x, hJ hx⟩ (hS ⟨x, hJ hx⟩ hx)

theorem isNoetherianRing_of_eq {k L : Type u} [Field k] [Field L] [Algebra k L] {S S' : Subalgebra k L} (h : S = S')
    [IsNoetherianRing S'] : IsNoetherianRing S := by
  subst h; assumption

theorem exists_det_submatrix_jacobianAt_eq_of_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {q e l n : ℕ} (h : l = n)
    (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (g : Fin l → MvPolynomial (Fin q) k)
    (hg : ∀ a, MvPolynomial.aeval θ (g a) = 0) (C' : Fin l → Fin q ⊕ Fin e) (hC' : Function.Injective C') :
    ∃ (g' : Fin n → MvPolynomial (Fin q) k) (C : Fin n → Fin q ⊕ Fin e),
      (∀ a, MvPolynomial.aeval θ (g' a) = 0) ∧ Function.Injective C ∧
      ((jacobianAt δ θ g).submatrix id C').det = ((jacobianAt δ θ g').submatrix id C).det := by
  subst h; exact ⟨g, C', hg, hC', rfl⟩

theorem jacobianMinors_subset_adjoin_range {k K : Type u} [Field k] [Field K] [Algebra k K] {q e : ℕ} (δ : Fin e → Derivation ℤ k k)
    (θ : Fin q → K) (D : ℕ) : jacobianMinors δ θ D ⊆ (Algebra.adjoin k (Set.range θ) : Set K) := by
  rintro x ⟨g', C, _, _, rfl⟩
  exact det_submatrix_jacobianAt_mem_adjoin_range δ θ g' C

variable (k : Type u) [Field k]

theorem fg_adjoin_image_adjoin_range_union_finite {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (i : K →ₐ[k] L) {q : ℕ}
    (θ : Fin q → K) (Q R : Set L) (hQ : Q.Finite) (hR : R.Finite) :
    (Algebra.adjoin k ((i '' (Algebra.adjoin k (Set.range θ) : Set K)) ∪ Q ∪ R)).FG := by
  have e : Algebra.adjoin k ((i '' (Algebra.adjoin k (Set.range θ) : Set K)) ∪ Q ∪ R) =
      Algebra.adjoin k (Set.range (i ∘ θ) ∪ Q ∪ R) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ((⟨a, ha, rfl⟩ | hx) | hx)
      · have h1 : i a ∈ (Algebra.adjoin k (Set.range θ)).map i := ⟨a, ha, rfl⟩
        rw [← Algebra.adjoin_image] at h1
        refine Algebra.adjoin_mono ?_ h1
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        exact Or.inl (Or.inl ⟨m, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
      · exact Algebra.subset_adjoin (Or.inr hx)
    · apply Algebra.adjoin_mono
      rintro x ((⟨m, rfl⟩ | hx) | hx)
      · exact Or.inl (Or.inl ⟨θ m, Algebra.subset_adjoin ⟨m, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  rw [e]
  have hfin : (Set.range (i ∘ θ) ∪ Q ∪ R).Finite := ((Set.finite_range _).union hQ).union hR
  exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset]⟩

theorem _root_.Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.nullChartSubalgebra_fg {e q : ℕ} (δ : Fin e → Derivation ℤ k k) (D M N₁ : ℕ) {K L : Type u} [Field K]
    [Algebra k K] [Field L] [Algebra k L] (i : K →ₐ[k] L) (θ : Fin q → K) (j ϖ : K) (lam : L) :
    (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam).FG := by
  classical
  let A : Subalgebra k K := Algebra.adjoin k (Set.range θ)
  have hAfg : A.FG := ⟨Finset.univ.image θ, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  haveI : IsNoetherianRing A := isNoetherianRing_of_fg hAfg
  let R : Set L := {lam, lam / (i j ^ 2 * i ϖ ^ M), i ϖ ^ N₁ / lam}
  obtain ⟨T, hTf, hTSubsetMinors, hT⟩ := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullPresentationChart.exists_finite_subset_forall_of_isNoetherianRing A (jacobianMinors δ θ D) (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullPresentationChart.jacobianMinors_subset_adjoin_range δ θ D)
  let O' : Subalgebra k L := Algebra.adjoin k ((i '' (A : Set K)) ∪ ((fun x => i x / i j) '' T) ∪ R)
  have hP := hT (fun x => i x / i j ∈ O')
    (by rw [map_zero, zero_div]; exact Subalgebra.zero_mem _)
    (fun x y hx hy => by rw [map_add, add_div]; exact Subalgebra.add_mem _ hx hy)
    (fun a ha x hx => by
      rw [map_mul, mul_div_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))) hx)
    (fun t ht => Algebra.subset_adjoin (Or.inl (Or.inr ⟨t, ht, rfl⟩)))
  have heq : nullChartSubalgebra k δ D M N₁ i θ j ϖ lam = O' := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro y ((hy | ⟨x, hx, rfl⟩) | hy)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl hy))
      · exact hP x hx
      · exact Algebra.subset_adjoin (Or.inr hy)
    · apply Algebra.adjoin_mono
      rintro y ((hy | ⟨t, ht, rfl⟩) | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr ⟨t, hTSubsetMinors ht, rfl⟩)
      · exact Or.inr hy
  rw [heq]
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullPresentationChart.fg_adjoin_image_adjoin_range_union_finite k i θ _ R (hTf.image _) (Set.toFinite _)

theorem nullPresentationChart_of_pBasisAndCoeffBoundOfMinorNeZero (hPBasisAndCoeffBound : PBasisAndCoeffBoundOfMinorNeZero k) : NullPresentationChart k := by
  classical
  intro hpk K L _ _ _ _ _ _ e q l D M N₁ s δ θ g σv ϖ lam hG hlD hg v τ j hj hϖA hϖ0 hM hlam hadj hch
  let A : Subalgebra k K := Algebra.adjoin k (Set.range θ)
  have hck : CharP k (ringExpChar k) := by
    have e2 : ringExpChar k = ringChar k := by
      have h1 : ringExpChar k = max (ringChar k) 1 := rfl
      have := hpk.two_le; omega
    rw [e2]; exact ringChar.charP k
  have hcK0 : CharP K (ringExpChar k) := (Algebra.charP_iff k K _).1 hck
  have hKk : ringExpChar K = ringExpChar k := by
    have e1 : ringChar K = ringExpChar k := ringChar.eq K _
    have h1 : ringExpChar K = max (ringChar K) 1 := rfl
    have := hpk.two_le; omega
  have hpK : (ringExpChar K).Prime := hKk ▸ hpk
  have hcK : CharP K (ringExpChar K) := hKk ▸ hcK0
  haveI : Fact (ringExpChar K).Prime := ⟨hpK⟩
  haveI : CharP L (ringExpChar K) := charP_of_injective_algebraMap (algebraMap K L).injective _
  have hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) τ :=
    (hPBasisAndCoeffBound hpk K K e q l D s δ θ g σv 0 ⊤ (C : K →+* MvPowerSeries (Fin D) K) hG hlD hg hch hj
      (fun _ _ => Subring.mem_top _) (Subring.mem_top _) (Subring.mem_top _) (fun _ _ => Subring.mem_top _)
      (fun f => by simp) (fun i => by simp) (by simp)).1
  have hsn := isPBasis_snoc_of_transcendental_of_adjoin_eq_top (ringExpChar K) τ hτ lam hlam hadj
  have hjA : j ∈ A := det_submatrix_jacobianAt_mem_adjoin_range δ θ g _
  have hj' : algebraMap K L j ≠ 0 := (map_ne_zero _).2 hj
  have hϖ' : algebraMap K L ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hlam0 : lam ≠ 0 := fun h => hlam (by rw [h]; exact isAlgebraic_zero)
  let Q : Set L := {y | ∃ x ∈ jacobianMinors δ θ D, y = algebraMap K L x / algebraMap K L j}
  let R : Set L := {lam, lam / (algebraMap K L j ^ 2 * algebraMap K L ϖ ^ M), algebraMap K L ϖ ^ N₁ / lam}
  let O₃ : Subalgebra k L := Algebra.adjoin k ((algebraMap K L '' (A : Set K)) ∪ Q ∪ R)
  have hChartSubalgebraEq : nullChartSubalgebra k δ D M N₁ (IsScalarTower.toAlgHom k K L) θ j ϖ lam = O₃ := rfl
  have hO3noeth : IsNoetherianRing O₃ := by
    haveI := isNoetherianRing_of_fg (nullChartSubalgebra_fg k δ D M N₁ (IsScalarTower.toAlgHom k K L) θ j ϖ lam)
    exact isNoetherianRing_of_eq hChartSubalgebraEq.symm
  haveI := hO3noeth
  have hAO : ∀ a ∈ A, algebraMap K L a ∈ O₃ := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
  have hlO : lam ∈ O₃ := Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  have hrO : lam / (algebraMap K L j ^ 2 * algebraMap K L ϖ ^ M) ∈ O₃ :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hQO : ∀ C' : Fin l → Fin q ⊕ Fin e, Function.Injective C' →
      algebraMap K L ((jacobianAt δ θ g).submatrix id C').det / algebraMap K L j ∈ O₃ := fun C' hC' => by
    obtain ⟨g', C'', hg', hC'', he⟩ := exists_det_submatrix_jacobianAt_eq_of_eq (n := q + e - D) (by omega) δ θ g hg C' hC'
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, ⟨g', C'', hg', hC'', he⟩, rfl⟩))
  have hljO : lam / algebraMap K L j ∈ O₃ := by
    have e : lam / algebraMap K L j =
        lam / (algebraMap K L j ^ 2 * algebraMap K L ϖ ^ M) * algebraMap K L j * algebraMap K L ϖ ^ M := by
      field_simp
    rw [e]; exact O₃.mul_mem (O₃.mul_mem hrO (hAO _ hjA)) (O₃.pow_mem (hAO _ hϖA) _)
  have hfrac := exists_mem_eq_div_of_adjoin_eq_top A hch.2.1 lam hadj O₃ hAO hlO
  have hNKb : ∀ T : L →+* MvPowerSeries (Fin D) L, (∀ f, constantCoeff (T f) = f) →
      (∀ i, T ((algebraMap K L ∘ τ) i) = C ((algebraMap K L ∘ τ) i) + X i) → T lam = C lam →
      ∀ f ∈ algebraMap K L '' (A : Set K), ∀ β : Fin D →₀ ℕ, β ≠ 0 →
        algebraMap K L j ^ (β.degree - 1) * coeff β (T f) ∈ O₃ := by
    intro T hT0 hTt hTl f hf β hβ
    obtain ⟨a, ha, rfl⟩ := hf
    let N : L →+* MvPowerSeries (Fin D) L := (rescaleConst lam).comp T
    have hN0 : ∀ f, constantCoeff (N f) = f := fun f => by
      show constantCoeff (rescaleConst _ (T f)) = f; rw [constantCoeff_rescaleConst, hT0]
    have hNt : ∀ i, N (algebraMap K L (τ i)) = C (algebraMap K L (τ i)) + C lam * X i := fun i => by
      show rescaleConst _ (T _) = _; rw [show T (algebraMap K L (τ i)) = _ from hTt i, map_add, rescaleConst_C, rescaleConst_X]; rfl
    have hNl : N lam = C lam := by show rescaleConst _ (T lam) = _; rw [hTl, rescaleConst_C]
    obtain ⟨o, ho, he⟩ := (hPBasisAndCoeffBound hpk K L e q l D s δ θ g σv lam O₃.toSubring N hG hlD hg hch hj
      hAO hlO hljO hQO hN0 hNt hNl).2 a ha β hβ
    have hc : coeff β (N (algebraMap K L a)) = lam ^ β.degree * coeff β (T (algebraMap K L a)) :=
      coeff_rescaleConst _ _ _
    obtain ⟨b, hb⟩ := exists_degree_eq_succ_of_ne_zero hβ
    rw [hc, hb, Nat.add_sub_cancel, pow_succ', div_pow] at he
    rw [hb, Nat.add_sub_cancel]
    have hne : lam * lam ^ b ≠ 0 := mul_ne_zero hlam0 (pow_ne_zero _ hlam0)
    have key : algebraMap K L j ^ b * coeff β (T (algebraMap K L a)) = o := by
      calc algebraMap K L j ^ b * coeff β (T (algebraMap K L a))
          = algebraMap K L j ^ b * (lam * lam ^ b * coeff β (T (algebraMap K L a))) / (lam * lam ^ b) := by
            rw [eq_div_iff hne]; ring
        _ = algebraMap K L j ^ b * (lam * (lam ^ b / algebraMap K L j ^ b) * o) / (lam * lam ^ b) := by
            rw [he]
        _ = o := by
            rw [div_eq_iff hne]; field_simp
    rw [key]; exact ho
  obtain ⟨pr, h1, h2, h3, h4, h5⟩ := exists_localPresentation_isAdaptedToChart_normalization (k := k) (ringExpChar K) (algebraMap K L ∘ τ) lam hsn O₃ hfrac
    (algebraMap K L '' (A : Set K)) Q
    (algebraMap K L j) (algebraMap K L ϖ) M N₁ rfl ⟨j, hjA, rfl⟩ ⟨ϖ, hϖA, rfl⟩ hj' hϖ' hlam0 hM
    (fun c => ⟨algebraMap k K c, A.algebraMap_mem c, (IsScalarTower.algebraMap_apply k K L c).symm⟩)
    (fun y ⟨x, hx, hy⟩ => ⟨_, ⟨x, jacobianMinors_subset_adjoin_range δ θ D hx, rfl⟩, hy⟩) hNKb
  refine ⟨pr, h1, h2, h3, h4, ?_⟩
  rw [hChartSubalgebraEq]; exact h5

theorem nullPresentationChart : NullPresentationChart k := nullPresentationChart_of_pBasisAndCoeffBoundOfMinorNeZero k (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.pBasisAndCoeffBoundOfMinorNeZero k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullPresentationChart
