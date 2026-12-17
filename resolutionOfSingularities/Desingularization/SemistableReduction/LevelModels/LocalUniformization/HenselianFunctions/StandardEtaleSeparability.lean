import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TransportDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace DerivationTransport

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isSeparable_adjoin_of_isStandardEtalePresentation {K : IntermediateField k Ω} (C : ValuationChart w K) {θ : Ω}
    {G : Polynomial Ω} (hG : C.IsStandardEtalePresentation θ G) {ι : Type} (z : ι → Ω) (ι₀ : C.CoordinateIndex → ι)
    (hz : ∀ j, z (ι₀ j) = C.coord j) (E : IntermediateField k Ω)
    (hE : E ≤ K ⊔ IntermediateField.adjoin k (Set.range z)) :
    ∀ a ∈ E, IsSeparable (IntermediateField.adjoin k (Set.range z)) a := by
  obtain ⟨-, hcoef, -, h0, h1, hR⟩ := hG
  set K₁ := IntermediateField.adjoin k (Set.range z) with hK₁
  have htK1 : ∀ j, C.coord j ∈ K₁ := fun j => IntermediateField.subset_adjoin k _ ⟨ι₀ j, hz j⟩
  have hx0 : C.x0 ∈ K₁ := by
    have hprod : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.boundaryCoord_ne_zero i
    have e : C.x0 = algebraMap k Ω C.π / ∏ i, C.x i := by
      rw [← C.prod_eq, mul_div_assoc, div_self hprod, mul_one]
    rw [e]
    exact div_mem (K₁.algebraMap_mem _) (prod_mem fun i _ => htK1 (Sum.inl i))
  have hB0 : ∀ F : IntermediateField k Ω, C.x0 ∈ F → (∀ j, C.coord j ∈ F) → ∀ x ∈ C.baseAlgebra, x ∈ F := by
    intro F hF0 hFt x hx
    have : C.baseAlgebra ≤ F.toSubalgebra.restrictScalars (groundValuationRing k w) :=
      Algebra.adjoin_le (by rintro _ (rfl | ⟨j, rfl⟩); exacts [hF0, hFt j])
    exact this hx
  obtain ⟨q, hq⟩ : G ∈ Polynomial.lifts (algebraMap K₁ Ω) :=
    (Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hB0 K₁ hx0 htK1 _ (hcoef n)⟩, rfl⟩
  replace hq : q.map (algebraMap K₁ Ω) = G := hq
  have hθsep : IsSeparable K₁ θ := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ResidueSeparability.isSeparable_of_aeval_derivative_ne_zero q θ ?_ ?_
    · rw [aeval_def, eval₂_eq_eval_map, hq]; exact h0
    · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hq]
      intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
  have hle : K₁⟮θ⟯ ≤ separableClosure K₁ Ω :=
    IntermediateField.adjoin_simple_le_iff.2 (mem_separableClosure_iff.2 hθsep)
  have hK1L : ∀ x ∈ K₁, x ∈ (K₁⟮θ⟯).restrictScalars k := fun x hx => (K₁⟮θ⟯).algebraMap_mem ⟨x, hx⟩
  have hsup : C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ} ≤
      ((K₁⟮θ⟯).restrictScalars k).toSubalgebra.restrictScalars (groundValuationRing k w) :=
    sup_le (fun y hy => hB0 _ (hK1L _ hx0) (fun j => hK1L _ (htK1 j)) y hy)
      (Algebra.adjoin_le (by rintro _ rfl; exact IntermediateField.mem_adjoin_simple_self K₁ _))
  have hR' : ∀ x ∈ C.R, x ∈ (K₁⟮θ⟯).restrictScalars k := by
    intro x hx
    rw [hR] at hx
    obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
    exact div_mem (hsup hg') (hsup hh')
  have hKle : K ≤ (K₁⟮θ⟯).restrictScalars k := by
    intro f hf
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C.exists_eq_div hf
    exact div_mem (hR' g hg) (hR' h hh)
  have hzle : IntermediateField.adjoin k (Set.range z) ≤ (K₁⟮θ⟯).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (K₁⟮θ⟯).algebraMap_mem ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  intro a ha
  exact mem_separableClosure_iff.1 (hle ((sup_le hKle hzle) (hE ha)))
end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

theorem algebraicIndependent_coord_gaussVariable_gaussTuple (X : ChartTower p K a FF ℓA) (Y : PushedEmbedding X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0)
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (ht : AlgebraicIndependent k X.C₁.coord) :
    AlgebraicIndependent k (Sum.elim X.C₁.coord (Fin.cons Y.u b : Fin (m + 1) → Ω)) := by
  set S := Algebra.adjoin k (Set.range X.C₁.coord) with hSdef
  have hSK : ∀ x ∈ S, x ∈ K := by
    intro x hx
    have : S ≤ K.toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact X.C₁.mem_field_of_mem_ring (X.C₁.coord_mem i))
    exact this hx
  set L₀ := adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange with hL₀def
  have hL₀ : adjoinParams K ![Y.u] ≤ L₀ := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    refine le_sup_right (a := adjoinParams K a) (subset_adjoin k _ ⟨Fin.castAdd _ 0, ?_⟩)
    simp
  have hKL₀ : K ≤ L₀ := le_trans le_sup_left hL₀
  have huL₀ : Y.u ∈ L₀ := hL₀ (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
  have hrz : ∀ i, 0 < (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; fin_cases j; simpa using Y.ru_pos
    · rw [Fin.append_right]; simp
  have hzS : AlgebraicIndependent S (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
    JacobianBound.algebraicIndependent_of_isGaussTuple (adjoinParams K a) (fun x => (le_sup_left : K ≤ adjoinParams K a) (hSK _ x.2))
      Subtype.val_injective Y.gauss hrz
  have huS : AlgebraicIndependent S ![Y.u] := by
    have := hzS.comp (fun _ : Fin 1 => Fin.castAdd (X.e + X.e) 0) (fun a b _ => Subsingleton.elim a b)
    convert this using 1
    funext i
    fin_cases i
    simp
  set S' := Algebra.adjoin S (Set.range ![Y.u]) with hS'def
  have hS'L₀ : ∀ x ∈ S', x ∈ L₀ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      simpa using huL₀
    | algebraMap s => exact hKL₀ (hSK _ s.2)
    | add x y _ _ hx hy => exact L₀.add_mem hx hy
    | mul x y _ _ hx hy => exact L₀.mul_mem hx hy
  have hbS' : AlgebraicIndependent S' b :=
    JacobianBound.algebraicIndependent_of_isGaussTuple L₀ (fun x => hS'L₀ _ x.2) Subtype.val_injective hb (fun i => (hr i).1)
  have hy : AlgebraicIndependent S (Sum.elim b ![Y.u]) :=
    AlgebraicIndependent.sumElim_iff.2 ⟨huS, hbS'⟩
  have hall : AlgebraicIndependent k (Sum.elim (Sum.elim b ![Y.u]) X.C₁.coord) :=
    AlgebraicIndependent.sumElim_iff.2 ⟨ht, hy⟩
  let f : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → (Fin m ⊕ Fin 1) ⊕ X.C₁.CoordinateIndex :=
    Sum.elim Sum.inr (Fin.cases (Sum.inl (Sum.inr 0)) (fun i => Sum.inl (Sum.inl i)))
  have hf : Function.Injective f := by
    rintro (i | j) (i' | j') h
    · simpa [f] using h
    · revert h; refine Fin.cases ?_ (fun l => ?_) j' <;> simp [f]
    · revert h; refine Fin.cases ?_ (fun l => ?_) j <;> simp [f]
    · revert h
      refine Fin.cases ?_ (fun l => ?_) j <;> refine Fin.cases ?_ (fun l' => ?_) j' <;> simp [f]
  have := hall.comp f hf
  convert this using 1
  funext i
  rcases i with i | j
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> simp [f]
end

end DerivationTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
