import Foliation.Curves.GlobalStep.GaloisStableBlowupThroughPoint

namespace Foliation.AllRanks.Local.FrameFreeCharts
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Curves.GlobalStep
open scoped Pointwise

universe u

def GaloisStableIdealChart : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (A : Subalgebra k K), IsAffineChart A →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L), (At : Set L) = integralClosureInField A →
  ∀ (S : Subalgebra k L), IsLocalRing S → (∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) →
  ∀ (Co : Finset L) (r : ℕ) (x' : Fin r → L) (α : L → L) (s : L → K),
    (∀ c ∈ Co, c ∈ S) → (∀ i, x' i ∈ Co) →
    IsIntegrallyClosed S → At ≤ S →
    (let C : Set L := (Algebra.adjoin k (Co : Set L) : Set L)
     let P : Set L := {z | ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b}
     let Pint : Set L := {x | ∃ p : Polynomial L, p.Monic ∧ (∀ j, p.coeff j ∈ P) ∧ p.eval x = 0}
     (S : Set L) = {z | ∃ a ∈ Pint, ∃ b ∈ Pint, b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b}) →
    (∀ c ∈ Co, α c ∈ At ∧ s c ∈ A ∧ s c ≠ 0 ∧ c = α c / algebraMap K L (s c) ∧
      ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ algebraMap K L (s c) = u * ∏ i, x' i ^ e i) →
    (∀ σ : L ≃ₐ[K] L, ∀ c ∈ Co, σ c ∈ S ∨ (σ c ≠ 0 ∧ (σ c)⁻¹ ∈ S ∧
      ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ σ (α c) = u * ∏ i, x' i ^ e i)) →
  ∀ (Sβ : Set K), Sβ.Finite → Sβ ⊆ A →
    (∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c) →
  ∀ (vt : L → ℝ), vt 1 = 1 → (∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1) →
    (∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) →
    (∀ a ∈ nonUnits S, vt a < 1) → (∀ c ∈ Co, vt (algebraMap K L (s c)) ≠ 0) →
  ∃ G : Set L, G.Finite ∧ G ⊆ At ∧ (∃ g ∈ G, g ≠ 0) ∧ (∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G) ∧
    S ∈ normalizedBlowup (spec At) (fun R => spanIn R G) ∧
    (∃ M : ℕ, ∀ f : Fin M → K, (∀ i, f i ∈ spanIn A Sβ) →
      algebraMap K L (∏ i, f i) ∈ (Submodule.span At G : Set L)) ∧
    (∀ z ∈ S, ∃ x ∈ At, ∃ y ∈ At, vt y ≠ 0 ∧ z = x / y) ∧
    ∃ j ∈ G, j ≠ 0 ∧ (∀ x ∈ G, x / j ∈ S) ∧
      ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ j = u * ∏ i, x' i ^ e i

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem prod_unit_mul_monomial {S : Subalgebra k L} {r : ℕ} {x' : Fin r → L} {ι : Type*} [Fintype ι] (g : ι → L)
    (hg : ∀ i, ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ g i = u * ∏ m, x' m ^ e m) :
    ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ ∏ i, g i = u * ∏ m, x' m ^ e m := by
  classical
  choose u e hu using hg
  refine ⟨∏ i, u i, fun m => ∑ i, e i m, S.prod_mem fun i _ => (hu i).1,
    Finset.prod_ne_zero_iff.2 fun i _ => (hu i).2.1, ?_, ?_⟩
  · rw [← Finset.prod_inv_distrib]; exact S.prod_mem fun i _ => (hu i).2.2.1
  · rw [Finset.prod_congr rfl fun i _ => (hu i).2.2.2, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun m _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem pow_unit_mul_monomial {S : Subalgebra k L} {r : ℕ} {x' : Fin r → L} {g : L} (n : ℕ)
    (hg : ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ g = u * ∏ m, x' m ^ e m) :
    ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ g ^ n = u * ∏ m, x' m ^ e m := by
  have := prod_unit_mul_monomial (S := S) (x' := x') (fun _ : Fin n => g) (fun _ => hg)
  simpa [Finset.prod_const] using this

end

theorem galoisStableIdealChart : GaloisStableIdealChart.{u} := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin
    hSβA h5 vt hv1 hvS hvmul hvnon hvs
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

  have hgm : ∀ i : (L ≃ₐ[K] L) × Co, ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧
      conjugateIdealGenerator α s Co S i = u * ∏ m, x' m ^ e m := by
    intro i
    unfold conjugateIdealGenerator
    split_ifs with h
    · obtain ⟨-, -, -, -, u, e, hu⟩ := h3 _ i.2.2; exact ⟨u, e, hu⟩
    · rcases h4 i.1 _ i.2.2 with h' | ⟨-, -, u, e, hu⟩
      · exact (h h').elim
      · exact ⟨u, e, hu⟩
  have hgS : ∀ i, conjugateIdealGenerator α s Co S i ∈ S := by
    intro i
    obtain ⟨u, e, huS, -, -, he⟩ := hgm i
    rw [he]; exact S.mul_mem huS (S.prod_mem fun m _ => S.pow_mem (hx'S m) _)
  have hgv : ∀ i, vt (conjugateIdealGenerator α s Co S i) ≠ 0 := by
    intro i
    have hsS : algebraMap K L (s i.2) ∈ S := hAtS (algebraMap_mem_of_coe_eq_integralClosureInField hAt (h3 _ i.2.2).2.1)
    by_cases h : i.1 (i.2 : L) ∈ S
    · have : conjugateIdealGenerator α s Co S i = algebraMap K L (s i.2) := by unfold conjugateIdealGenerator; rw [if_pos h]
      rw [this]; exact hvs _ i.2.2
    · have hg : conjugateIdealGenerator α s Co S i = i.1 (α i.2) := by unfold conjugateIdealGenerator; rw [if_neg h]
      rcases h4 i.1 _ i.2.2 with h' | ⟨h0, hinv, -⟩
      · exact (h h').elim
      · have heq : algebraMap K L (s i.2) = conjugateIdealGenerator α s Co S i * (i.1 (i.2 : L))⁻¹ := by
          rw [hg, algEquiv_apply_numerator_eq hs0 hc i]; field_simp
        intro hz
        apply hvs _ i.2.2
        rw [heq, (hvmul _ (hgS i) _ hinv).1, hz, zero_mul]
  have hjS : productIdealGenerator α s Co S ∈ S := hAtS (hGAt hjG)
  have hvj : vt (productIdealGenerator α s Co S) ≠ 0 := by
    unfold productIdealGenerator
    rw [map_prod_of_multiplicativeOn hv1 hvmul Finset.univ _ (fun i _ => hgS i)]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hgv i
  refine ⟨productIdealGenerators α s Sβ N Co, productIdealGenerators_finite α s Sβ N Co hSβfin, hGAt, ⟨_, hjG, hj0⟩,
    fun σ x hx => algEquiv_apply_mem_productIdealGenerators α s Sβ N Co σ hx, hSn, ⟨N * Fintype.card ((L ≃ₐ[K] L) × Co), ?_⟩,
    exists_fraction_with_value_ne_zero At S (normal_of_coe_eq_integralClosureInField hAt) hAtS vt hv1 hvS hvmul hvnon (productIdealGenerators α s Sβ N Co) hGAt _ (hGAt hjG) hvj R hR hd hST,
    productIdealGenerator α s Co S, hjG, hj0, fun x hx => div_productIdealGenerator_mem hx'S h5 hs0 hc hexp hx, prod_unit_mul_monomial _ hgm⟩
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

theorem existsGaloisStableBlowupThroughPoint_of_galoisStableIdealChart (hG : GaloisStableIdealChart.{u}) : ExistsGaloisStableBlowupThroughPoint.{u} := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin
    hSβA h5 vt hv1 hvS hvmul hvnon hvg
  have hx'S : ∀ m, x' m ∈ S := fun m => hCo _ (hx' m)
  have hvs : ∀ c ∈ Co, vt (algebraMap K L (s c)) ≠ 0 := by
    obtain ⟨g0, hg0, hvg0⟩ := hvg
    obtain ⟨c0, hc0S, hc0⟩ := h5 g0 hg0
    have hpS : (∏ i, x' i) ∈ S := S.prod_mem fun i _ => hx'S i
    have hvp : vt (∏ i, x' i) ≠ 0 := by
      intro hz; apply hvg0; rw [hc0, (hvmul _ hpS _ hc0S).1, hz, zero_mul]
    rw [map_prod_of_multiplicativeOn hv1 hvmul Finset.univ _ (fun i _ => hx'S i)] at hvp
    have hvx : ∀ i, vt (x' i) ≠ 0 := fun i => (Finset.prod_ne_zero_iff.1 hvp) i (Finset.mem_univ i)
    intro c hc
    obtain ⟨-, -, -, -, u, e, huS, hu0, hui, he⟩ := h3 c hc
    have hmS : (∏ i, x' i ^ e i) ∈ S := S.prod_mem fun i _ => S.pow_mem (hx'S i) _
    rw [he, (hvmul _ huS _ hmS).1, map_prod_of_multiplicativeOn hv1 hvmul Finset.univ _ (fun i _ => S.pow_mem (hx'S i) _)]
    refine mul_ne_zero (map_ne_zero_of_isUnitIn_of_multiplicativeOn hv1 hvmul ⟨huS, hu0, hui⟩) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [map_pow_of_multiplicativeOn hv1 hvmul (hx'S i)]; exact pow_ne_zero _ (hvx i)
  obtain ⟨G, h1, h2', h3', h4', h5', h6', h7', -⟩ :=
    hG k K A hA L At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin hSβA h5 vt hv1 hvS
      hvmul hvnon hvs
  exact ⟨G, h1, h2', h3', h4', h5', h6', h7'⟩

theorem semivaluation_denominator_ne_zero {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    {S : Subalgebra k L} {Co : Finset L} {r : ℕ} {x' : Fin r → L} {α : L → L} {s : L → K} {At : Subalgebra k L}
    {A : Subalgebra k K} {Sβ : Set K} {vt : L → ℝ}
    (hx'S : ∀ m, x' m ∈ S)
    (h3 : ∀ c ∈ Co, α c ∈ At ∧ s c ∈ A ∧ s c ≠ 0 ∧ c = α c / algebraMap K L (s c) ∧
      ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ algebraMap K L (s c) = u * ∏ i, x' i ^ e i)
    (h5 : ∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c)
    (hv1 : vt 1 = 1) (hvmul : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b))
    (hvg : ∃ g ∈ Sβ, vt (algebraMap K L g) ≠ 0) :
    ∀ c ∈ Co, vt (algebraMap K L (s c)) ≠ 0 := by
  obtain ⟨g0, hg0, hvg0⟩ := hvg
  obtain ⟨c0, hc0S, hc0⟩ := h5 g0 hg0
  have hpS : (∏ i, x' i) ∈ S := S.prod_mem fun i _ => hx'S i
  have hvp : vt (∏ i, x' i) ≠ 0 := by
    intro hz; apply hvg0; rw [hc0, (hvmul _ hpS _ hc0S).1, hz, zero_mul]
  rw [map_prod_of_multiplicativeOn hv1 hvmul Finset.univ _ (fun i _ => hx'S i)] at hvp
  have hvx : ∀ i, vt (x' i) ≠ 0 := fun i => (Finset.prod_ne_zero_iff.1 hvp) i (Finset.mem_univ i)
  intro c hc
  obtain ⟨-, -, -, -, u, e, huS, hu0, hui, he⟩ := h3 c hc
  have hmS : (∏ i, x' i ^ e i) ∈ S := S.prod_mem fun i _ => S.pow_mem (hx'S i) _
  rw [he, (hvmul _ huS _ hmS).1, map_prod_of_multiplicativeOn hv1 hvmul Finset.univ _ (fun i _ => S.pow_mem (hx'S i) _)]
  refine mul_ne_zero (map_ne_zero_of_isUnitIn_of_multiplicativeOn hv1 hvmul ⟨huS, hu0, hui⟩) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  rw [map_pow_of_multiplicativeOn hv1 hvmul (hx'S i)]; exact pow_ne_zero _ (hvx i)

end Foliation.AllRanks.Local.FrameFreeCharts
