import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegrallyClosedPolynomialAdjoin
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def adjoinAwayProd (i : K →ₐ[k] L) (W : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L) : Subalgebra k L :=
  localizationAway (W.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a)

section
variable (i : K →ₐ[k] L) (W : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L)

theorem map_sup_adjoin_le_adjoinAwayProd : W.map i ⊔ Algebra.adjoin k (Set.range v) ≤ adjoinAwayProd i W v :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem prod_inv_mem_adjoinAwayProd : (∏ a, v a)⁻¹ ∈ adjoinAwayProd i W v := Algebra.subset_adjoin (Or.inr rfl)

theorem var_mem_adjoinAwayProd (a : ι) : v a ∈ adjoinAwayProd i W v := map_sup_adjoin_le_adjoinAwayProd i W v (var_mem_sup_adjoin _ v a)

theorem apply_mem_adjoinAwayProd {f : K} (hf : f ∈ W) : i f ∈ adjoinAwayProd i W v :=
  map_sup_adjoin_le_adjoinAwayProd i W v ((le_sup_left : W.map i ≤ _) ((apply_mem_map_iff i W f).2 hf))

theorem var_inv_mem_adjoinAwayProd (hv0 : ∀ a, v a ≠ 0) (a : ι) : (v a)⁻¹ ∈ adjoinAwayProd i W v := by
  classical
  have hP0 : (∏ b ∈ Finset.univ.erase a, v b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hv0 b
  have e : (v a)⁻¹ = (∏ a, v a)⁻¹ * ∏ b ∈ Finset.univ.erase a, v b := by
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), mul_inv, mul_assoc, inv_mul_cancel₀ hP0,
      mul_one]
  rw [e]
  exact mul_mem (prod_inv_mem_adjoinAwayProd i W v) (prod_mem fun b _ => var_mem_adjoinAwayProd i W v b)

theorem mem_adjoinAwayProd_of_isIntegral (hB : SubalgebraSpecProperties k) {W : Subalgebra k K} (hW : IsPoint W) (hv : AlgebraicIndependent i.fieldRange v)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : L, IsIntegral (adjoinAwayProd i W v) x → x ∈ adjoinAwayProd i W v := by
  have hpt := hB.pt hW
  haveI : IsIntegrallyClosed W := hpt.2.2.2.2.2.1
  haveI : IsIntegrallyClosed (W.map i) :=
    IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective W i i.toRingHom.injective).toRingEquiv
  haveI := isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (W.map i) v (algebraicIndependent_of_le_fieldRange i _ (mem_fieldRange_of_mem_map i W) v hv)
  have hm : (∏ a, v a) ∈ W.map i ⊔ Algebra.adjoin k (Set.range v) := prod_mem fun a _ => var_mem_sup_adjoin _ v a
  have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  haveI : IsIntegrallyClosed (adjoinAwayProd i W v) := isIntegrallyClosed_localizationAway hB (W.map i ⊔ Algebra.adjoin k (Set.range v)) hm hm0
  apply mem_of_isIntegral_of_isIntegrallyClosed (adjoinAwayProd i W v)
  intro z
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_adjoin_eq_top i W hpt.2.2.1 v htop z
  exact ⟨a, map_sup_adjoin_le_adjoinAwayProd i W v ha, b, map_sup_adjoin_le_adjoinAwayProd i W v hb, hb0, rfl⟩
end

theorem powIdeal_subset {π : IdealSheaf k K} {W : Subalgebra k K} (h : π W ⊆ W) (n : ℕ) : powIdeal π n W ⊆ W := by
  have h1 : Submodule.span W (π W) ≤ 1 :=
    Submodule.span_le.2 fun f hf => Submodule.mem_one.2 ⟨⟨f, h hf⟩, rfl⟩
  have h2 : ∀ n : ℕ, Submodule.span W (π W) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (ih ha)
      obtain ⟨z, rfl⟩ := Submodule.mem_one.1 (h1 hb)
      exact Submodule.mem_one.2 ⟨y * z, by rw [map_mul]⟩
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (h2 n hx)
  exact y.2

theorem one_mem_powIdeal {π : IdealSheaf k K} {W : Subalgebra k K} (h : (1 : K) ∈ π W) (n : ℕ) : (1 : K) ∈ powIdeal π n W := by
  have := Submodule.pow_mem_pow (Submodule.span W (π W)) (Submodule.subset_span h) n
  rw [one_pow] at this
  exact this

theorem cubeChart_eq_adjoinAwayProd (i : K →ₐ[k] L) {π : IdealSheaf k K} {W : Subalgebra k K} {ι : Type} [Fintype ι] (v : ι → L) (N : ι → ℕ)
    (hsub : π W ⊆ W) (h1 : (1 : K) ∈ π W) (hv0 : ∀ a, v a ≠ 0)
    (hnorm : ∀ x : L, IsIntegral (adjoinAwayProd i W v) x → x ∈ adjoinAwayProd i W v) : cubeChart i W π v N = adjoinAwayProd i W v := by
  unfold cubeChart
  have hin : Algebra.adjoin k ((W.map i : Set L) ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) W) =
      adjoinAwayProd i W v := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x ((hx | ⟨a, rfl⟩) | hx)
      · exact map_sup_adjoin_le_adjoinAwayProd i W v ((le_sup_left : W.map i ≤ _) hx)
      · exact var_mem_adjoinAwayProd i W v a
      · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨f, hf, rfl⟩ := hx
        show i f / v a ∈ _
        rw [div_eq_mul_inv]
        exact mul_mem (apply_mem_adjoinAwayProd i W v (powIdeal_subset hsub _ hf)) (var_inv_mem_adjoinAwayProd i W v hv0 a)
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · refine (sup_le (fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))) (Algebra.adjoin_le ?_) :
          W.map i ⊔ Algebra.adjoin k (Set.range v) ≤ _) hx
        rintro _ ⟨a, rfl⟩
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, ← Finset.prod_inv_distrib]
        refine prod_mem fun a _ => Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, 1, one_mem_powIdeal h1 _, ?_⟩))
        simp
  rw [hin]
  exact normalization_eq_of_forall_isIntegral _ hnorm

theorem adjoinAwayProd_le_laurentSubalgebra (i : K →ₐ[k] L) (w : SeminormPoint k K) {ι : Type} [Fintype ι] (v : ι → L) (hv0 : ∀ a, v a ≠ 0) :
    adjoinAwayProd i w.R v ≤ laurentSubalgebra (i := i) (w := w) (v := v) := by
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · refine (sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_) :
      w.R.map i ⊔ Algebra.adjoin k (Set.range v) ≤ laurentSubalgebra (i := i) (w := w) (v := v)) hx
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
      exact memLaurentRing_apply_of_mem_support hf
    · rintro _ ⟨a, rfl⟩
      exact memLaurentRing_var a
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ hm0, map_one]⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
