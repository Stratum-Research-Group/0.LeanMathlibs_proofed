import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImageSupplement
open scoped BigOperators TensorProduct
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.isInterior_append_zero {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
    (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') {α : Fin r → ℤ} (hα : α ∈ Q)
    (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) {q : Fin r → ℤ} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append q 0) := by
  refine ⟨hQ q hq.1, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := hq.2 α hα
  obtain ⟨m, hm⟩ := hα'.2 a ha
  refine ⟨m * n, ?_⟩
  have h1 : Fin.append (n • q - α) (0 : Fin l → ℤ) ∈ Q' := hQ _ hn
  have e1 : (Fin.append (n • q - α) (0 : Fin l → ℤ)) = n • Fin.append q 0 - Fin.append α 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroAddHom_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroAddHom_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroAddHom_apply, map_sub, map_nsmul]
  rw [e1] at h1
  have : (m * n) • (Fin.append q (0 : Fin l → ℤ)) - a =
      m • (n • Fin.append q 0 - Fin.append α 0) + (m • Fin.append α 0 - a) := by
    rw [mul_nsmul', smul_sub]; abel
  rw [this]
  exact Q'.add_mem (Q'.nsmul_mem h1 m) hm

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (t : Fin l → K'ˣ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.lift_laurentMonomialHom_mem (B : Subalgebra k K') {n : ℕ} {Q₁ : AddSubmonoid (Fin n → ℤ)} (e₁ : Fin n → K'ˣ)
    (he : ∀ q ∈ Q₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ q ∈ B) (a : AddMonoidAlgebra k Q₁) :
    AddMonoidAlgebra.lift k K' Q₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.laurentMonomialHom e₁).comp (AddMonoidHom.toMultiplicative Q₁.subtype)) a ∈ B := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact B.add_mem hf hg
  | single q b =>
    rw [AddMonoidAlgebra.lift_single]
    exact B.smul_mem (he q q.2) b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_mem (B : Subalgebra k K') {n : ℕ} {Q₁ : AddSubmonoid (Fin n → ℤ)} (e₁ : Fin n → K'ˣ) {c : ℕ}
    (y : Fin c → K') (he : ∀ q ∈ Q₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ q ∈ B) (hy : ∀ i, y i ∈ B) (m : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q₁ c) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials k Q₁ e₁ y m ∈ B := by
  induction m using MvPolynomial.induction_on with
  | C a => simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials] using _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.lift_laurentMonomialHom_mem B e₁ he a
  | add f g hf hg =>
    rw [RingHom.map_add (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials k Q₁ e₁ y)]
    exact B.add_mem hf hg
  | mul_X f i hf => rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_X]; exact B.mul_mem hf (hy i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.range_baseChangeChartEval : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) : Set K') := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing_induction T hQ with
    | h0 => simp
    | hadd x y hx hy => rw [map_add]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t)).add_mem hx hy
    | hm m s =>
      rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toBaseChangeChartRing]
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t)).mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_mem _ _ _ (fun q hq => ?_) (fun i => ?_) m) ?_
      · exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
      · have hy : T.y i ∈ Set.range T.σ := ⟨_, T.σy i⟩
        rw [T.range] at hy
        exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.algebraMap_mem_mapToExtensionField hy))
      · have hs : T.σ s ∈ (A : Set K) := by rw [← T.range]; exact ⟨s, rfl⟩
        exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.algebraMap_mem_mapToExtensionField hs))
  · let Rg : Subalgebra k K' :=
      { (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t).range with
        algebraMap_mem' := fun a => ⟨algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q' T.c a), by
          exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_algebraMap T hQ t _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_toricConst k Q' _ _ a)⟩ }
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) ≤ Rg := by
      apply Algebra.adjoin_le
      rintro _ (⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩)
      · have ha' : a ∈ (A : Set K) := ha
        rw [← T.range] at ha'
        obtain ⟨s, rfl⟩ := ha'
        exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toBaseChangeChartRing T hQ t s⟩
      · exact ⟨algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q' T.c ⟨q, hq⟩),
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_algebraMap T hQ t _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_toricMonomial k Q' _ _ _)⟩
    intro x hx
    exact this hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toricConst (a : k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q' T.c a)) = algebraMap k K' a :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_algebraMap T hQ t _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_toricConst k Q' _ _ a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toricMonomial (q : Q') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q' T.c q)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) (q : Fin (r + l) → ℤ) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_algebraMap T hQ t _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_toricMonomial k Q' _ _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_X (i : Fin T.c) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (MvPolynomial.X i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coordsInExtension T K' i :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_algebraMap T hQ t _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.evalMonomials_X k Q' _ _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_interiorTerm_mem_span (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ T.G ∈ Ideal.span {s : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ | ∃ q : Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (q : Fin (r + l) → ℤ) ∧
      s = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q' T.c q)} := by
  suffices key : ∀ x ∈ Ideal.span {s : T.S | ∃ q : Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q (q : Fin r → ℤ) ∧
      s = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q T.c q)}, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ x ∈ Ideal.span {s : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ | ∃ q : Q',
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (q : Fin (r + l) → ℤ) ∧ s = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q' T.c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q' T.c q)} from
    key _ T.Gint
  intro x hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    refine Ideal.subset_span ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroSubmonoidHom hQ q, ?_, ?_⟩
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.isInterior_append_zero hQ T.αint.1 hα' hq
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendZeroPolyHom_toricMonomial]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImageSupplement
