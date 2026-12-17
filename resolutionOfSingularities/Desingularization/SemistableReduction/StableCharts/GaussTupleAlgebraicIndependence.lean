import Desingularization.SemistableReduction.StableCharts.DerivationTransport
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleTranscendenceDegree
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace DerivationTransport

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isSeparable_of_le_sup_adjoin_of_isStandardEtale {K : IntermediateField k Ω} (C : MonomialChart w K) {θ : Ω}
    {G : (MvPolynomial C.CoordinateIndex k)[X]} (hG : C.IsStandardEtale θ G) {ι : Type} (z : ι → Ω) (ι₀ : C.CoordinateIndex → ι)
    (hz : ∀ j, z (ι₀ j) = C.coordinates j) (E : IntermediateField k Ω)
    (hE : E ≤ K ⊔ IntermediateField.adjoin k (Set.range z)) :
    ∀ a ∈ E, IsSeparable (IntermediateField.adjoin k (Set.range z)) a := by
  obtain ⟨-, -, h0, h1, hR⟩ := hG
  set K₁ := IntermediateField.adjoin k (Set.range z) with hK₁
  have htK1 : ∀ j, C.coordinates j ∈ K₁ := fun j => IntermediateField.subset_adjoin k _ ⟨ι₀ j, hz j⟩
  set τ1 : C.CoordinateIndex → K₁ := fun j => ⟨C.coordinates j, htK1 j⟩ with hτ1
  have hHne : (derivative (G.map (MvPolynomial.aeval (R := k) C.coordinates).toRingHom)).eval θ ≠ 0 :=
    fun e => by
      rw [e, map_zero] at h1
      exact zero_ne_one h1
  have hθsep : IsSeparable K₁ θ := by
    refine Desingularization.SemistableReduction.LocalMonomialization.ResidueAndValueIndependence.isSeparable_of_aeval_derivative_ne_zero
      (G.map (MvPolynomial.aeval (R := k) τ1).toRingHom) θ ?_ ?_
    · rw [Desingularization.SemistableReduction.Charts.DualDerivations.aeval_map_mvPolynomialAeval_eq_eval K₁ τ1 (fun _ => rfl)]
      exact h0
    · rw [derivative_map, Desingularization.SemistableReduction.Charts.DualDerivations.aeval_map_mvPolynomialAeval_eq_eval K₁ τ1 (fun _ => rfl),
        ← derivative_map]
      exact hHne
  have hle : K₁⟮θ⟯ ≤ separableClosure K₁ Ω :=
    IntermediateField.adjoin_simple_le_iff.2 (mem_separableClosure_iff.2 hθsep)
  have hR' : ∀ x ∈ C.R, x ∈ IntermediateField.adjoin k (insert θ (Set.range C.coordinates)) := by
    intro x hx
    rw [hR] at hx
    obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ hg')
      (IntermediateField.algebra_adjoin_le_adjoin k _ hh')
  have hA : IntermediateField.adjoin k (insert θ (Set.range C.coordinates)) ≤
      (K₁⟮θ⟯).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | ⟨j, rfl⟩)
    · exact IntermediateField.mem_adjoin_simple_self K₁ x
    · exact (K₁⟮θ⟯).algebraMap_mem (τ1 j)
  have hKle : K ≤ (K₁⟮θ⟯).restrictScalars k := by
    intro f hf
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C.exists_eq_div hf
    exact div_mem (hA (hR' g hg)) (hA (hR' h hh))
  have hzle : IntermediateField.adjoin k (Set.range z) ≤ (K₁⟮θ⟯).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (K₁⟮θ⟯).algebraMap_mem ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  intro a ha
  exact mem_separableClosure_iff.1 (hle ((sup_le hKle hzle) (hE ha)))
end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem algebraicIndependent_coordinates_cons_of_isGaussTuple (X : ChartTowerData p K a FF ℓA) (Y : PushedEmbedding X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0)
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (ht : AlgebraicIndependent k X.C₁.coordinates) :
    AlgebraicIndependent k (Sum.elim X.C₁.coordinates (Fin.cons Y.u b : Fin (m + 1) → Ω)) := by
  set S := Algebra.adjoin k (Set.range X.C₁.coordinates) with hSdef
  have hSK : ∀ x ∈ S, x ∈ K := by
    intro x hx
    have : S ≤ K.toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact X.C₁.mem_field_of_mem_localRing (X.C₁.coordinates_mem i))
    exact this hx
  set L₀ := adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange with hL₀def
  have hL₀ : adjoinTuple K ![Y.u] ≤ L₀ := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    refine le_sup_right (a := adjoinTuple K a) (subset_adjoin k _ ⟨Fin.castAdd _ 0, ?_⟩)
    simp
  have hKL₀ : K ≤ L₀ := le_trans le_sup_left hL₀
  have huL₀ : Y.u ∈ L₀ := hL₀ (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
  have hrz : ∀ i, 0 < (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; fin_cases j; simpa using Y.ru_pos
    · rw [Fin.append_right]; simp
  have hzS : AlgebraicIndependent S (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
    JacobianBound.algebraicIndependent_of_isGaussTuple (adjoinTuple K a) (fun x => (le_sup_left : K ≤ adjoinTuple K a) (hSK _ x.2))
      Subtype.val_injective Y.gauss hrz
  have huS : AlgebraicIndependent S ![Y.u] := by
    have := hzS.comp (fun _ : Fin 1 => Fin.castAdd (X.e + X.e) 0)
      (fun a b _ => Subsingleton.elim a b)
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
  have hall : AlgebraicIndependent k (Sum.elim (Sum.elim b ![Y.u]) X.C₁.coordinates) :=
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
end Desingularization.SemistableReduction.FormalFlows
