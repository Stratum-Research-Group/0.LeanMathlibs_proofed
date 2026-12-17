import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def subalgebraToAmbient (R : Subalgebra (groundValuationRing k w) K) : Subalgebra (groundValuationRing k w) Ω where
  carrier := {f | ∃ g ∈ R, (g : Ω) = f}
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, R.mul_mem ha hb, rfl⟩
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, R.add_mem ha hb, rfl⟩
  algebraMap_mem' c := ⟨algebraMap _ K c, R.algebraMap_mem c, rfl⟩

theorem mem_subalgebraToAmbient {R : Subalgebra (groundValuationRing k w) K} {f : K} : (f : Ω) ∈ subalgebraToAmbient R ↔ f ∈ R := by
  constructor
  · rintro ⟨g, hg, e⟩
    have hgf : g = f := Subtype.ext e
    exact hgf ▸ hg
  · intro hf
    exact ⟨f, hf, rfl⟩

theorem subalgebraToAmbient_eq_map (R : Subalgebra (groundValuationRing k w) K) : subalgebraToAmbient R = R.map (K.val.restrictScalars (groundValuationRing k w)) := by
  ext f
  exact Iff.rfl

theorem prod_semistableVar_eq_algebraMap (O : Type u) [CommRing O] (r c s : ℕ) (π : O) :
    ∏ i, SemistablePolynomialRing.semistableVar O r c s π i = algebraMap O (SemistablePolynomialRing O r c s π) π := by
  have h1 : (Ideal.Quotient.mk _ (∏ i : Fin (r + 1), (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) O)) : StandardSemistableRing O r π) =
      Ideal.Quotient.mk _ (MvPolynomial.C π) := Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  show ∏ i, MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i)) = _
  rw [← map_prod, ← map_prod, h1]
  rfl

theorem coe_mvPolynomial_aeval_field {s : ℕ} (W : Fin s → K) (P : MvPolynomial (Fin s) k) :
    ((MvPolynomial.aeval W P : K) : Ω) = MvPolynomial.aeval (fun l => (W l : Ω)) P := by
  show K.val (MvPolynomial.aeval W P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem coe_mvPolynomial_aeval_groundValuationRing {s : ℕ} (W : Fin s → K) (P : MvPolynomial (Fin s) (groundValuationRing k w)) :
    ((MvPolynomial.aeval W P : K) : Ω) = MvPolynomial.aeval (fun l => (W l : Ω)) P := by
  show (K.val.restrictScalars (groundValuationRing k w)) (MvPolynomial.aeval W P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem polynomial_map_aeval_coe {s : ℕ} (W : Fin s → K) (G : (MvPolynomial (Fin s) (groundValuationRing k w))[X]) :
    G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom =
      (G.map (MvPolynomial.aeval W).toRingHom).map K.val.toRingHom := by
  have e : (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom = K.val.toRingHom.comp (MvPolynomial.aeval W).toRingHom :=
    RingHom.ext fun P => (coe_mvPolynomial_aeval_groundValuationRing (w := w) W P).symm
  rw [e, Polynomial.map_map]

theorem coe_polynomial_eval (p : K[X]) (g : K) : ((p.eval g : K) : Ω) = (p.map K.val.toRingHom).eval (g : Ω) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom K.val.toRingHom g).symm

section
variable {r c s : ℕ} {π : groundValuationRing k w} {R : Subalgebra (groundValuationRing k w) K} {x : Fin (r + 1) → K} {y : Fin c → K} {W : Fin s → K}

theorem semistableVar_mem (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) (i : Fin (r + 1)) : x i ∈ R := by
  obtain ⟨-, -, ⟨E, f, -, hx, -, -, -, hR⟩, -⟩ := h
  refine (hR _).2 ⟨_, (f (SemistablePolynomialRing.semistableVar _ r c s π i)).2, 1, E.one_mem, map_one _, ?_⟩
  rw [div_one, hx]

theorem smallVar_mem (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) (j : Fin c) : y j ∈ R := by
  obtain ⟨-, -, ⟨E, f, -, -, hy, -, -, hR⟩, -⟩ := h
  refine (hR _).2 ⟨_, (f (SemistablePolynomialRing.smallVar _ r c s π j)).2, 1, E.one_mem, map_one _, ?_⟩
  rw [div_one, hy]

theorem residueVar_mem (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) (l : Fin s) : W l ∈ R := by
  obtain ⟨-, -, ⟨E, f, -, -, -, hW, -, hR⟩, -⟩ := h
  refine (hR _).2 ⟨_, (f (SemistablePolynomialRing.residueVar _ r c s π l)).2, 1, E.one_mem, map_one _, ?_⟩
  rw [div_one, hW]

theorem restrictValuation_le_one_of_mem (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) : ∀ g ∈ R, restrictValuation w K g ≤ 1 := by
  obtain ⟨-, -, ⟨E, f, -, -, -, -, hle, hR⟩, -⟩ := h
  intro g hg
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := (hR g).1 hg
  rw [map_div₀, hb1, div_one]
  exact hle a ha

theorem prod_semistableVar_eq_of_isEtaleSemistableChart (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    x 0 * ∏ i : Fin r, x i.succ = algebraMap k K π := by
  obtain ⟨-, -, ⟨E, f, -, hx, -⟩, -⟩ := h
  have e := congrArg (fun z => ((f z : E) : K)) (prod_semistableVar_eq_algebraMap (groundValuationRing k w) r c s π)
  simp only [map_prod, AlgHom.commutes, SubmonoidClass.coe_finsetProd, hx, Subalgebra.coe_algebraMap] at e
  rw [← Fin.prod_univ_succ (f := x), e]
  rfl

theorem prod_coe_semistableVar_eq_of_isEtaleSemistableChart (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    (x 0 : Ω) * ∏ i : Fin r, (x i.succ : Ω) = algebraMap k Ω π := by
  have e := congrArg (fun z : K => (z : Ω)) (prod_semistableVar_eq_of_isEtaleSemistableChart h)
  simpa using e

theorem valuesMulIndependent_coe_semistableVar (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuesMulIndependent k w (fun i : Fin r => (x i.succ : Ω)) := by
  obtain ⟨h0, h1⟩ := h.2.2.2.2.2.2.2
  exact ⟨fun i e => h0 i (Subtype.ext e), fun a γ hγ he => h1 a γ hγ he⟩

theorem residuesAlgebraicIndependent_coe_residueVar (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) :
    Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k w (fun l => (W l : Ω)) := by
  intro P h1 h2
  have hP := h.2.2.2.2.2.2.1 P h1 h2
  show w _ = 1
  rw [← coe_mvPolynomial_aeval_field]
  exact hP

end
end Desingularization.SemistableReduction.LevelSubrings
