import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ProductChartOfGaussTuple
namespace ApproximableElements
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem range_append {N M : ℕ} (a : Fin N → Ω) (c : Fin M → Ω) :
    Set.range (Fin.append a c) = Set.range a ∪ Set.range c := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a c j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a c j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd M j, Fin.append_left a c j⟩
    · exact ⟨Fin.natAdd N j, Fin.append_right a c j⟩

theorem range_snoc {n : ℕ} (v : Fin n → Ω) (l : Ω) :
    Set.range (Fin.snoc v l : Fin (n + 1) → Ω) = insert l (Set.range v) := by
  rw [Fin.snoc_eq_cons_rotate]
  rw [show (fun i => (Fin.cons l v : Fin (n + 1) → Ω) (finRotate _ i)) =
    (Fin.cons l v : Fin (n + 1) → Ω) ∘ (finRotate (n + 1)) from rfl,
    (finRotate (n + 1)).surjective.range_comp, Fin.range_cons]

theorem isGaussTuple_comp_perm {n : ℕ} {u : Fin n → Ω} (hG : IsGaussTuple w K.val u 1) (e : Fin n ≃ Fin n) :
    IsGaussTuple w K.val (u ∘ e) 1 := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective, MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

theorem isGaussTuple_and_isGaussVariable_of_snoc {n : ℕ} {v : Fin n → Ω} {l : Ω} (hG : IsGaussTuple w K.val (Fin.snoc v l : Fin (n + 1) → Ω) 1) :
    IsGaussTuple w K.val v 1 ∧ IsGaussVariable w (K ⊔ adjoin k (Set.range v)) l ∧ w l = 1 := by
  have hc : (Fin.snoc v l : Fin (n + 1) → Ω) ∘ (finRotate (n + 1)).symm = (Fin.cons l v : Fin (n + 1) → Ω) := by
    funext i
    have := congrFun (Fin.snoc_eq_cons_rotate v l) ((finRotate (n + 1)).symm i)
    rw [Function.comp_apply, this, Equiv.apply_symm_apply]
  have h' := isGaussTuple_comp_perm hG (finRotate (n + 1)).symm
  rw [hc] at h'
  refine ⟨?_, ?_, ?_⟩
  · have := isGaussTuple_tail h'
    rwa [Fin.tail_cons] at this
  · have := isGaussVariable_head h'
    rwa [Fin.tail_cons, Fin.cons_zero] at this
  · have := h'.1 0
    rwa [Fin.cons_zero] at this

theorem sup_adjoin_insert (R₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (S : Set Ω) (l : Ω) :
    R₀ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (insert l S) = R₀ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) S ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {l} := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) (Algebra.adjoin_le ?_)
    rintro x (rfl | hx)
    · exact (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {x} ≤ _) (Algebra.subset_adjoin rfl)
    · exact (le_sup_left : R₀ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) S ≤ _)
        ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) S ≤ R₀ ⊔ _) (Algebra.subset_adjoin hx))
  · exact sup_le (sup_le le_sup_left ((Algebra.adjoin_mono (Set.subset_insert l S)).trans le_sup_right))
      ((Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert l S))).trans le_sup_right)

theorem isApproximable_mono {S S' : Set Ω} (h : S ⊆ S') {z : Ω} (hz : IsApproximable w S z) : IsApproximable w S' z := fun ε hε => by
  obtain ⟨x, hx, h'⟩ := hz ε hε
  exact ⟨x, h hx, h'⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem mem_localHenselization_sup_adjoin_of_snoc (hP : HenselizationHasPrimitiveHenselRoot k Ω w)
    (hProd : ExistsProductChartOfGaussTuple k Ω w) (C : ValuationChart w K) {n : ℕ} (v : Fin n → Ω) (l : Ω) {ω : Ω}
    (hω1 : w ω = 1) (hω : ∀ n : ℕ, 0 < n → w (ω ^ n - 1) = 1) (hωv : ω ∈ Set.range v)
    (hG : IsGaussTuple w K.val (Fin.snoc v l : Fin (n + 1) → Ω) 1) {z : Ω}
    (hz : z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range (Fin.snoc v l : Fin (n + 1) → Ω))))
    (hza : IsApproximable w ((K ⊔ adjoin k (Set.range v) : IntermediateField k Ω) : Set Ω) z) : z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range v)) := by
  obtain ⟨-, hGl, hl1⟩ := isGaussTuple_and_isGaussVariable_of_snoc hG
  obtain ⟨D, hD, -⟩ := hProd K C _ _ hG
  have hBL : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range v) ≤ (K ⊔ adjoin k (Set.range v)).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) :=
    sup_le (fun f hf => (le_sup_left : K ≤ K ⊔ adjoin k (Set.range v)) (C.mem_field_of_mem_ring hf))
      (Algebra.adjoin_le fun x hx => (le_sup_right : adjoin k (Set.range v) ≤ K ⊔ _) (subset_adjoin k _ hx))
  have hD' : D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range v) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {l}) := by
    rw [hD, range_snoc, sup_adjoin_insert]
  have hL' : K ⊔ adjoin k (Set.range (Fin.snoc v l : Fin (n + 1) → Ω)) ≤ K ⊔ adjoin k (Set.range v) ⊔ k⟮l⟯ := by
    refine sup_le (le_sup_left.trans le_sup_left) ((adjoin_le_iff).2 ?_)
    rw [range_snoc]
    rintro x (rfl | hx)
    · exact (le_sup_right : k⟮x⟯ ≤ _) (mem_adjoin_simple_self k x)
    · exact (le_sup_left : K ⊔ adjoin k (Set.range v) ≤ _)
        ((le_sup_right : adjoin k (Set.range v) ≤ K ⊔ _) (subset_adjoin k _ hx))
  have hz' : z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range v) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {l}) := by
    rw [range_snoc, sup_adjoin_insert] at hz
    exact hz
  have hωB : ω ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range v) :=
    (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range v) ≤ _) (Algebra.subset_adjoin hωv)
  exact mem_localHenselization_of_mem_sup_adjoin hω1 hω hP hωB hBL hGl hl1 D hD' hL' hz' hza

theorem mem_localHenselization_sup_adjoin_of_append (hP : HenselizationHasPrimitiveHenselRoot k Ω w)
    (hProd : ExistsProductChartOfGaussTuple k Ω w) (C : ValuationChart w K) {ω : Ω} (hω1 : w ω = 1) (hω : ∀ n : ℕ, 0 < n → w (ω ^ n - 1) = 1) :
    ∀ (M N : ℕ) (a : Fin N → Ω) (c : Fin M → Ω), ω ∈ Set.range a → IsGaussTuple w K.val (Fin.append a c) 1 → ∀ z,
      z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range (Fin.append a c))) →
      IsApproximable w ((K ⊔ adjoin k (Set.range a) : IntermediateField k Ω) : Set Ω) z → z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))
  | 0, N, a, c, _, _, z, hz, _ => by
    have : Set.range (Fin.append a c) = Set.range a := by
      rw [range_append, Set.range_eq_empty c, Set.union_empty]
    rwa [this] at hz
  | M + 1, N, a, c, hωa, hG, z, hz, hza => by
    have e : Fin.append a c = Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) := by
      rw [← Fin.append_snoc, Fin.snoc_init_self]
    have hG2 : IsGaussTuple w K.val (Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) : Fin (N + M + 1) → Ω) 1 :=
      e ▸ hG
    have hGi : IsGaussTuple w K.val (Fin.append a (Fin.init c)) 1 := (isGaussTuple_and_isGaussVariable_of_snoc hG2).1
    have hz2 : z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)
        (Set.range (Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) : Fin (N + M + 1) → Ω))) := e ▸ hz
    have hωv : ω ∈ Set.range (Fin.append a (Fin.init c)) := by
      rw [range_append]
      exact Or.inl hωa
    refine mem_localHenselization_sup_adjoin_of_append hP hProd C hω1 hω M N a (Fin.init c) hωa hGi z ?_ hza
    refine mem_localHenselization_sup_adjoin_of_snoc hP hProd C _ _ hω1 hω hωv hG2 hz2 (isApproximable_mono ?_ hza)
    refine SetLike.coe_subset_coe.2 (sup_le_sup_left (adjoin.mono _ _ _ ?_) K)
    rw [range_append]
    exact Set.subset_union_left

theorem mem_localHenselization_sup_adjoin_of_append_of_pos (hP : HenselizationHasPrimitiveHenselRoot k Ω w)
    (hProd : ExistsProductChartOfGaussTuple k Ω w) (C : ValuationChart w K) (M N : ℕ) (a : Fin N → Ω) (c : Fin M → Ω) (hN : 0 < N)
    (hGa : IsGaussTuple w K.val a 1) (hG : IsGaussTuple w K.val (Fin.append a c) 1) : ∀ z,
      z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range (Fin.append a c))) →
      IsApproximable w ((K ⊔ adjoin k (Set.range a) : IntermediateField k Ω) : Set Ω) z →
        z ∈ localHenselization w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact mem_localHenselization_sup_adjoin_of_append hP hProd C (hGa.1 0) (valuation_pow_sub_one_eq_one_of_isGaussVariable (isGaussVariable_head hGa) (hGa.1 0)) M _ a c ⟨0, rfl⟩ hG

end ApproximableElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
