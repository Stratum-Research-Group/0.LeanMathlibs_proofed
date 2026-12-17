import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.NormalForm
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature

lemma jacobian_constant {j : ℕ} {R : Type u} [NormedField R] (τ : Fin j → series j R) :
    constantCoeff (jacobian τ) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)).det := by
  unfold jacobian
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
  [CharP P p] {G : GlobalFrame p j P}

theorem range_automorphism [CompleteSpace P] {v : Fin j → series j P} (hv : autIdentityComponent v) {σ : G.E →+* G.E}
    (hσ : Signature G v σ) (hb : ∀ g : series j P, IsBounded g → IsBounded (subst v g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧
      supNorm (f ^ p ^ e - subst v g) ≤ c) : σ.fieldRange = ⊤ := by
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (v a)).det‖ = 1 := by
    rw [← jacobian_constant]; exact hv.1.2
  obtain ⟨Gi, hGi, hG1, -⟩ := inv_zero (fun m => (hv.1.1 m).1) hv.2 hdet
  refine eq_top_of_automorphism hσ hb hon hrad le_rfl (fun m => ?_) (isClosed_range hσ)
  have hGb : IsBounded (Gi m) := hGi.isBounded m
  refine ⟨G.ψ ⟨Gi m, (G.O_eq _).2 hGb⟩, hσ.2 _ _ ?_⟩
  rw [G.u_eq, ← comp_eq_subst hv.2]
  exact (hG1 m).symm

open Polynomial in
theorem finrank_root [PerfectRing P p] {a : Fin j} {π : P} (hπ : ‖π‖ < 1) {σ : G.E →+* G.E}
    (hσ : Signature G (artinSchreier p a π) σ) (hb : ∀ g : series j P, IsBounded g → IsBounded (subst (artinSchreier p a π) g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f ^ p ^ e - subst (artinSchreier p a π) g) ≤ c) :
    Module.finrank σ.fieldRange G.E = p := by
  set K := σ.fieldRange
  set ua := G.ψ (G.u a)
  have hcst : σ (const G π) = const G π := automorphism_constant hσ.2 π
  let ck : K := ⟨const G π ^ (p - 1), ⟨const G π ^ (p - 1), by rw [map_pow, hcst]⟩⟩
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
    have h := automorphism_unit_root hσ a
    rw [if_pos rfl] at h
    simp only [q, map_sub, map_add, map_mul, aeval_X_pow, aeval_X, aeval_C]
    show ua ^ p - ((const G π ^ (p - 1)) * ua + σ ua) = 0
    rw [h]; ring
  have hint : _root_.IsIntegral K ua := ⟨q, hqm, by rwa [← aeval_def]⟩
  set F := (IntermediateField.adjoin K {ua}).toSubfield
  have hKF : K ≤ F := fun x hx => (IntermediateField.adjoin K {ua}).algebraMap_mem ⟨x, hx⟩
  have hF : F = ⊤ := by
    refine eq_top_of_automorphism hσ hb hon hrad hKF (fun m => ?_)
      (isClosed_adjoint K (isClosed_range hσ) (large_mem_range hσ hon) hint)
    by_cases hm : m = a
    · subst hm; exact IntermediateField.subset_adjoin K {ua} (Set.mem_singleton _)
    · have h := automorphism_unit_root hσ m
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
    have := linearIndependent_root hσ hπ (n + 1) (by omega) (fun i => ((g.coeff i : K) : G.E))
      (fun i => (g.coeff i).2) hsum n (Nat.lt_succ_self n)
    have hlc : g.coeff n = 1 := minpoly.monic hint
    rw [hlc] at this
    exact one_ne_zero this

end Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature
