import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.ClosedSubfields
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives

lemma constantCoeff_jacobian {j : ℕ} {R : Type u} [NormedField R] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    ← coeff_zero_eq_constantCoeff_apply]
  show ((0 : Fin j →₀ ℕ) b + 1 : ℕ) * coeff (0 + Finsupp.single b 1) (τ a) = _
  simp

lemma finrank_top_subfield {E : Type u} [Field E] : Module.finrank (⊤ : Subfield E) E = 1 := by
  rw [← Subfield.relfinrank_top_right, Subfield.relfinrank_self]

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

theorem fieldRange_eq_top_of_isAutFixingOrigin [CompleteSpace P] {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) {σ : G.E →+* G.E}
    (hσ : IsIsometricSubstitution G v σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst v g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst v g) ≤ c) : σ.fieldRange = ⊤ := by
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (v a)).det‖ = 1 := by
    rw [← constantCoeff_jacobian]; exact hv.1.2
  obtain ⟨Gi, hGi, hG1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hv.1.1 m).1) hv.2 hdet
  refine eq_top_of_fieldRange_le_of_isClosed hσ hb hon hrad le_rfl (fun m => ?_) (isClosed_fieldRange hσ)
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Gi m) := hGi.hasBoundedCoeffs m
  refine ⟨G.ψ ⟨Gi m, (G.O_eq _).2 hGb⟩, hσ.2 _ _ ?_⟩
  rw [G.u_eq, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2]; exact (hG1 m).symm

open Polynomial in
theorem finrank_fieldRange_artinSchreierSubst [PerfectRing P p] {a : Fin j} {π : P} (hπ : ‖π‖ < 1) {σ : G.E →+* G.E}
    (hσ : IsIsometricSubstitution G (artinSchreierSubst p a π) σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (artinSchreierSubst p a π) g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst (artinSchreierSubst p a π) g) ≤ c) :
    Module.finrank σ.fieldRange G.E = p := by
  set K := σ.fieldRange
  set ua := G.ψ (G.u a)
  have hcst : σ (gaussFieldConst G π) = gaussFieldConst G π := apply_gaussFieldConst_of_subst hσ.2 π
  let ck : K := ⟨gaussFieldConst G π ^ (p - 1), ⟨gaussFieldConst G π ^ (p - 1), by rw [map_pow, hcst]⟩⟩
  let sk : K := ⟨σ ua, ⟨ua, rfl⟩⟩
  set q : K[X] := Polynomial.X ^ p - (Polynomial.C ck * Polynomial.X + Polynomial.C sk)
  have hdeg1 : (Polynomial.C ck * Polynomial.X + Polynomial.C sk).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hp2 := hp.out.two_le
  have hqm : q.Monic := monic_X_pow_sub (by
    refine lt_of_le_of_lt (degree_le_of_natDegree_le hdeg1) ?_
    exact_mod_cast (by omega : 1 < p))
  have hqdeg : q.natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]; omega
  have hqroot : aeval ua q = 0 := by
    have h := apply_psi_pBasis_of_artinSchreierSubst hσ a
    rw [if_pos rfl] at h
    simp only [q, map_sub, map_add, map_mul, aeval_X_pow, aeval_X, aeval_C]
    show ua ^ p - ((gaussFieldConst G π ^ (p - 1)) * ua + σ ua) = 0
    rw [h]; ring
  have hint : IsIntegral K ua := ⟨q, hqm, by rwa [← aeval_def]⟩
  set F := (IntermediateField.adjoin K {ua}).toSubfield
  have hKF : K ≤ F := fun x hx => (IntermediateField.adjoin K {ua}).algebraMap_mem ⟨x, hx⟩
  have hF : F = ⊤ := by
    refine eq_top_of_fieldRange_le_of_isClosed hσ hb hon hrad hKF (fun m => ?_)
      (isClosed_adjoin_integral K (isClosed_fieldRange hσ) (exists_one_lt_norm_mem_fieldRange hσ hon) hint)
    by_cases hm : m = a
    · subst hm; exact IntermediateField.subset_adjoin K {ua} (Set.mem_singleton _)
    · have h := apply_psi_pBasis_of_artinSchreierSubst hσ m
      rw [if_neg hm] at h
      exact hKF ⟨_, h⟩
  have hadj : IntermediateField.adjoin K {ua} = ⊤ := by
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    have : x ∈ F := by rw [hF]; trivial
    exact this
  rw [← IntermediateField.finrank_top', ← hadj, IntermediateField.adjoin.finrank hint]
  apply le_antisymm
  · exact (natDegree_le_natDegree (minpoly.min K ua hqm hqroot)).trans hqdeg.le
  · by_contra hlt
    rw [not_le] at hlt
    set g := minpoly K ua
    set n := g.natDegree
    have hsum : ∑ i ∈ Finset.range (n + 1), ((g.coeff i : K) : G.E) * ua ^ i = 0 := by
      have := minpoly.aeval K ua
      rw [aeval_eq_sum_range] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
    have := eq_zero_of_sum_mul_pow_eq_zero_of_artinSchreierSubst hσ hπ (n + 1) (by omega) (fun i => ((g.coeff i : K) : G.E))
      (fun i => (g.coeff i).2) hsum n (Nat.lt_succ_self n)
    have hlc : g.coeff n = 1 := minpoly.monic hint
    rw [hlc] at this
    exact one_ne_zero this

end Desingularization.SemistableReduction.UniversalPolydiscs.PartialDerivatives
