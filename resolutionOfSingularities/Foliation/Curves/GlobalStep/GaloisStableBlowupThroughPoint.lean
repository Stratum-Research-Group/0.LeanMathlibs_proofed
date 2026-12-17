import Foliation.Curves.GlobalStep.FractionWithNonzeroValue
import Foliation.Curves.GlobalStep.NormOfGaloisStableIdeal
import Foliation.Curves.GlobalStep.BlowupGaloisDescentAssembly

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra
open scoped Pointwise

universe u

theorem prod_mem_prod_submodule {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (s : Finset ι)
    (M : ι → Submodule R A) (x : ι → A) (h : ∀ i ∈ s, x i ∈ M i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem existsGaloisStableBlowupThroughPoint : ExistsGaloisStableBlowupThroughPoint.{u} := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin
    hSβA h5 vt hv1 hvS hvmul hvnon hvg
  have := perfectBaseField_of_charZero' k
  classical
  have hs0 : ∀ c ∈ Co, s c ≠ 0 := fun c hc => (h3 c hc).2.2.1
  have hc : ∀ c ∈ Co, c = α c / algebraMap K L (s c) := fun c hc => (h3 c hc).2.2.2.1
  have hx'S : ∀ m, x' m ∈ S := fun m => hCo _ (hx' m)
  obtain ⟨N, hexp⟩ := exists_hasExponentBounds α s Co S x'
    (fun c hc => by obtain ⟨-, -, -, -, u, e, -, -, hu, he⟩ := h3 c hc; exact ⟨u, e, hu, he⟩)
    (fun σ c hc => by
      rcases h4 σ c hc with h | ⟨h0, hi, u, e, -, -, hu, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, hi, u, e, hu, he⟩)
  have hGAt : productIdealGenerators α s Sβ N Co ⊆ At :=
    productIdealGenerators_subset α s Sβ N Co hAt hSβA (fun c hc => (h3 c hc).1) (fun c hc => (h3 c hc).2.1)
  have hjG : productIdealGenerator α s Co S ∈ productIdealGenerators α s Sβ N Co := productIdealGenerator_mem_productIdealGenerators
  have hj0 : productIdealGenerator α s Co S ≠ 0 := productIdealGenerator_ne_zero hs0 hc hexp
  obtain ⟨R, hR, hd, hST, hSn⟩ := exists_dominated_mem_normalizedBlowup At S hSloc hSfrac hSint hAtS Co h2 (productIdealGenerators α s Sβ N Co) (productIdealGenerator α s Co S)
    hjG hj0 (fun x hx => div_productIdealGenerator_mem hx'S h5 hs0 hc hexp hx) (fun c hcC => exists_mem_productIdealGenerators_div_eq_coordinate hs0 hc hexp hCo c hcC)
  obtain ⟨g0, hg0, hvg0⟩ := hvg
  have hjS : productIdealGenerator α s Co S ∈ S := hAtS (hGAt hjG)
  have hvj : vt (productIdealGenerator α s Co S) ≠ 0 := by
    have hx0 : (∏ _i : (L ≃ₐ[K] L) × Co, algebraMap K L (g0 ^ N)) ∈ productIdealGenerators α s Sβ N Co :=
      prod_mem_productIdealGenerators α s Sβ N Co _ fun i => Or.inr ⟨g0 ^ N, Set.pow_mem_pow hg0, rfl⟩
    have hq := div_productIdealGenerator_mem hx'S h5 hs0 hc hexp hx0
    have hg0S : algebraMap K L g0 ∈ S := hAtS (algebraMap_mem_of_coe_eq_integralClosureInField hAt (hSβA hg0))
    have heq : ∀ X : L, X = productIdealGenerator α s Co S * (X / productIdealGenerator α s Co S) := fun X => by field_simp
    have hvx0 : vt (∏ _i : (L ≃ₐ[K] L) × Co, algebraMap K L (g0 ^ N)) ≠ 0 := by
      rw [map_prod_of_multiplicativeOn hv1 hvmul Finset.univ _ (fun i _ => by rw [map_pow]; exact S.pow_mem hg0S N)]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by
        rw [map_pow, map_pow_of_multiplicativeOn hv1 hvmul hg0S]; exact pow_ne_zero _ hvg0
    intro h; apply hvx0; rw [heq (∏ _i : (L ≃ₐ[K] L) × Co, algebraMap K L (g0 ^ N)), (hvmul _ hjS _ hq).1, h, zero_mul]
  refine ⟨productIdealGenerators α s Sβ N Co, productIdealGenerators_finite α s Sβ N Co hSβfin, hGAt, ⟨_, hjG, hj0⟩,
    fun σ x hx => algEquiv_apply_mem_productIdealGenerators α s Sβ N Co σ hx, hSn, ⟨N * Fintype.card ((L ≃ₐ[K] L) × Co), ?_⟩,
    exists_fraction_with_value_ne_zero At S (normal_of_coe_eq_integralClosureInField hAt) hAtS vt hv1 hvS hvmul hvnon (productIdealGenerators α s Sβ N Co) hGAt _ (hGAt hjG) hvj R hR hd hST⟩
  intro f hf
  let e : Fin N × ((L ≃ₐ[K] L) × Co) ≃ Fin (N * Fintype.card ((L ≃ₐ[K] L) × Co)) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans finProdFinEquiv
  rw [map_prod, ← e.prod_comp, Fintype.prod_prod_type_right]
  have hgen : ∀ t : (L ≃ₐ[K] L) × Co, ∏ u : Fin N, algebraMap K L (f (e (u, t))) ∈
      Submodule.span At (conjugateIdealGenerators α s Sβ N Co t) := by
    intro t
    rw [← map_prod]
    have h1 : ∏ u : Fin N, f (e (u, t)) ∈ (Submodule.span A Sβ) ^ N := by
      have := prod_mem_submodule_pow_card (Submodule.span A Sβ) Finset.univ (fun u => f (e (u, t)))
        (fun u _ => hf _)
      simpa using this
    rw [Submodule.span_pow] at h1
    have h2 := algebraMap_mem_span_image_of_mem_spanIn A At (fun a ha => algebraMap_mem_of_coe_eq_integralClosureInField hAt ha) (S := Sβ ^ N) h1
    exact Submodule.span_mono Set.subset_union_right h2
  have := prod_mem_prod_submodule Finset.univ (fun t => Submodule.span At (conjugateIdealGenerators α s Sβ N Co t)) _ (fun t _ => hgen t)
  rw [Submodule.prod_span] at this
  exact this

end Foliation.Curves.GlobalStep
