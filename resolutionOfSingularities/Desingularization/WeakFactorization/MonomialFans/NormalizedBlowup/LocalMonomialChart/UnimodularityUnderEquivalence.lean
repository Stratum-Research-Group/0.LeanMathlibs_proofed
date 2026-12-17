import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.LocalMonomialChart.DualMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {m : ℕ}

theorem intPairing_single (c : Fin m → ℤ) (i : Fin m) : intPairing c (Pi.single i 1) = c i := by
  simp [intPairing, Pi.single_apply]

theorem eq_sum_single_of_supportedIn (S : Finset (Fin m)) (y : Fin m → ℤ) (hy : SupportedIn S y) :
    y = ∑ i ∈ S, y i • (Pi.single i 1 : Fin m → ℤ) := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact hy j h

theorem isUnimodularVertex_of_le (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ)
    (hΓ : ∀ γ ∈ Γ, ∀ i, g i ≤ γ i) :
    IsUnimodularVertex S Γ g (fun i => Pi.single i 1) (fun i => Pi.single i 1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hj hi
  · intro i hi j hj
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hj hi
  · intro i _ j _
    rw [intPairing_single]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rw [if_neg hne, Pi.single_eq_of_ne hne.symm]
  · intro y hy
    simp only [intPairing_single]
    exact eq_sum_single_of_supportedIn S y hy
  · intro c hc
    simp only [intPairing_single, vertexMonoid, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, hmem⟩ i _
      let P : AddSubmonoid (Fin m → ℤ) :=
        { carrier := {v | ∀ i, 0 ≤ v i}
          add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
          zero_mem' := fun _ => le_rfl }
      have hle : AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ))) ≤ P := by
        rw [AddSubmonoid.closure_le]
        rintro v (hv | ⟨γ, hγ, rfl⟩)
        · simp only [unitVectors, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv
          obtain ⟨j, _, rfl⟩ := hv
          intro i
          simp only [Pi.single_apply]
          split_ifs <;> norm_num
        · intro i
          have := hΓ γ hγ i
          simp only [Pi.sub_apply]
          linarith
      have h0 : 0 ≤ (n • c) i := hle hmem i
      simp only [Pi.smul_apply, nsmul_eq_mul] at h0
      by_contra hneg
      have : (n : ℤ) * c i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) (not_le.mp hneg)
      linarith
    · intro h
      refine ⟨1, one_pos, ?_⟩
      rw [one_nsmul, eq_sum_single_of_supportedIn S c hc]
      apply AddSubmonoid.sum_mem
      intro i hi
      have : c i • (Pi.single i 1 : Fin m → ℤ) = (c i).toNat • (Pi.single i 1 : Fin m → ℤ) := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (h i hi)]
      rw [this]
      apply AddSubmonoid.nsmul_mem
      apply AddSubmonoid.subset_closure
      left
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}
  (L : LocalMonomialChart X D ξ R)

theorem LocalMonomialChart.choose_index_eq {l : Fin L.chart.r} (h : ∃ l', L.index l' = L.index l) : h.choose = l := by
  exact L.inj h.choose_spec

theorem LocalMonomialChart.ofChartExponents_index (a : Fin L.chart.r → ℤ) (l : Fin L.chart.r) : L.ofChartExponents a (L.index l) = a l := by
  simp only [LocalMonomialChart.ofChartExponents]
  rw [dif_pos ⟨l, rfl⟩]
  exact congrArg a (L.choose_index_eq _)

theorem LocalMonomialChart.ofChartExponents_of_not_mem_range (a : Fin L.chart.r → ℤ) {i : Fin m} (hi : ¬ ∃ l, L.index l = i) : L.ofChartExponents a i = 0 := by
  simp only [LocalMonomialChart.ofChartExponents]
  rw [dif_neg hi]

noncomputable def LocalMonomialChart.ofChartExponentsHom : (Fin L.chart.r → ℤ) →+ (Fin m → ℤ) where
  toFun := L.ofChartExponents
  map_zero' := by
    funext i; by_cases h : ∃ l, L.index l = i
    · obtain ⟨l, rfl⟩ := h; rw [L.ofChartExponents_index]; rfl
    · rw [L.ofChartExponents_of_not_mem_range _ h]; rfl
  map_add' a b := by
    funext i; by_cases h : ∃ l, L.index l = i
    · obtain ⟨l, rfl⟩ := h; simp only [Pi.add_apply, L.ofChartExponents_index]
    · simp only [Pi.add_apply, L.ofChartExponents_of_not_mem_range _ h, add_zero]

theorem LocalMonomialChart.ofChartExponentsHom_apply (a : Fin L.chart.r → ℤ) : L.ofChartExponentsHom a = L.ofChartExponents a := rfl

theorem LocalMonomialChart.intPairing_ofChartExponents (c : Fin m → ℤ) (b : Fin L.chart.r → ℤ) :
    intPairing c (L.ofChartExponents b) = ∑ l, L.toChartExponents c l * b l := by
  classical
  unfold intPairing
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image L.index))]
  · rw [Finset.sum_image (fun x _ y _ h => L.inj h)]
    simp only [L.ofChartExponents_index, L.toChartExponents_apply]
  · intro i _ hi
    rw [L.ofChartExponents_of_not_mem_range _ (by simpa using hi), mul_zero]

theorem LocalMonomialChart.sum_componentIndices {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    ∑ i ∈ componentIndices ξ R, f i = ∑ l, f (L.index l) := by
  classical
  have hS : componentIndices ξ R = Finset.univ.image L.index := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hi
      exact L.index_surjective i hi
    · rintro ⟨l, rfl⟩
      exact L.index_mem_componentIndices l
  rw [hS, Finset.sum_image (fun x _ y _ h => L.inj h)]

theorem addEquiv_apply_eq_sum {r : ℕ} (G : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (a : Fin r → ℤ) (l : Fin r) :
    G a l = ∑ l', a l' * G (Pi.single l' 1) l := by
  conv_lhs => rw [eq_sum_single_of_supportedIn Finset.univ a (fun i hi => absurd (Finset.mem_univ i) hi)]
  rw [map_sum, Finset.sum_apply]
  simp only [map_zsmul, Pi.smul_apply, smul_eq_mul]

theorem LocalMonomialChart.exists_isUnimodularVertex_of_addEquiv (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (G : (Fin L.chart.r → ℤ) ≃+ (Fin L.chart.r → ℤ))
    (hM : ∀ c, SupportedIn (componentIndices ξ R) c → (c ∈ vertexMonoid (componentIndices ξ R) Γ g ↔ ∀ l, 0 ≤ G (L.toChartExponents c) l)) :
    ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex (componentIndices ξ R) Γ g r u := by
  classical
  let rr : Fin m → Fin m → ℤ := fun i =>
    if h : ∃ l, L.index l = i then L.ofChartExponents (fun l' => G (Pi.single l' 1) h.choose) else 0
  let uu : Fin m → Fin m → ℤ := fun i =>
    if h : ∃ l, L.index l = i then L.ofChartExponents (G.symm (Pi.single h.choose 1)) else 0
  have hr : ∀ l, rr (L.index l) = L.ofChartExponents (fun l' => G (Pi.single l' 1) l) := by
    intro l
    simp only [rr]
    rw [dif_pos ⟨l, rfl⟩, L.choose_index_eq]
  have hu : ∀ l, uu (L.index l) = L.ofChartExponents (G.symm (Pi.single l 1)) := by
    intro l
    simp only [uu]
    rw [dif_pos ⟨l, rfl⟩, L.choose_index_eq]
  have hpair : ∀ c l, intPairing c (rr (L.index l)) = G (L.toChartExponents c) l := by
    intro c l
    rw [hr, L.intPairing_ofChartExponents, addEquiv_apply_eq_sum G (L.toChartExponents c) l]
  refine ⟨rr, uu, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i _
    by_cases h : ∃ l, L.index l = i
    · obtain ⟨l, rfl⟩ := h
      rw [hr]
      exact L.ofChartExponents_supportedIn _
    · simp only [rr, dif_neg h]
      intro j _
      rfl
  · intro i _
    by_cases h : ∃ l, L.index l = i
    · obtain ⟨l, rfl⟩ := h
      rw [hu]
      exact L.ofChartExponents_supportedIn _
    · simp only [uu, dif_neg h]
      intro j _
      rfl
  · intro i hi j hj
    obtain ⟨l, rfl⟩ := L.index_surjective i hi
    obtain ⟨l'', rfl⟩ := L.index_surjective j hj
    rw [hpair, hu, L.toChartExponents_ofChartExponents, AddEquiv.apply_symm_apply]
    rcases eq_or_ne l l'' with rfl | hne
    · simp
    · rw [if_neg (L.inj.ne hne), Pi.single_eq_of_ne hne.symm]
  · intro y hy
    have key : ∑ l, G (L.toChartExponents y) l • L.ofChartExponents (G.symm (Pi.single l 1)) =
        L.ofChartExponents (∑ l, G (L.toChartExponents y) l • G.symm (Pi.single l 1)) := by
      simp only [← L.ofChartExponentsHom_apply, map_sum, map_zsmul]
    have key2 : ∑ l, G (L.toChartExponents y) l • G.symm (Pi.single l 1) = L.toChartExponents y := by
      conv_rhs => rw [← G.symm_apply_apply (L.toChartExponents y),
        eq_sum_single_of_supportedIn Finset.univ (G (L.toChartExponents y)) (fun i hi => absurd (Finset.mem_univ i) hi)]
      rw [map_sum]
      simp only [map_zsmul]
    conv_lhs => rw [← L.ofChartExponents_toChartExponents hy]
    rw [L.sum_componentIndices]
    simp only [hpair, hu]
    rw [key, key2]
  · intro c hc
    rw [hM c hc]
    constructor
    · intro h i hi
      obtain ⟨l, rfl⟩ := L.index_surjective i hi
      rw [hpair]
      exact h l
    · intro h l
      rw [← hpair]
      exact h _ (L.index_mem_componentIndices l)

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
