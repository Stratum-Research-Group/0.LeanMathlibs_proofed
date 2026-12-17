import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DifferenceOperator
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : GlobalFrame p j P}

variable (G) in
def Signature (W : Fin j → series j P) (σ : G.E →+* G.E) : Prop :=
  (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ f f' : G.O, (f' : series j P) = subst W (f : series j P) → σ (G.ψ f) = G.ψ f'

section
variable {a : Fin j} {π : P} {σ : G.E →+* G.E}

lemma hasBoundedCoeffs_root (m : Fin j) : IsBounded (artinSchreier p a π m : series j P) := by
  unfold artinSchreier
  split_ifs
  · exact hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (hasBoundedCoeffs_X _) _) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _))
  · exact hasBoundedCoeffs_X _

lemma automorphism_unit_root (hσ : Signature G (artinSchreier p a π) σ) (b : Fin j) :
    σ (G.ψ (G.u b)) = if b = a then G.ψ (G.u a) ^ p - const G π ^ (p - 1) * G.ψ (G.u a)
      else G.ψ (G.u b) := by
  have h0 := root_constantCoeff_eq_zero (p := p) a π
  have h := hσ.2 (G.u b) ⟨artinSchreier p a π b, (G.O_eq _).2 (hasBoundedCoeffs_root b)⟩
    (by rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_zero h0)])
  rw [h]
  split_ifs with hb
  · subst hb
    have : (⟨artinSchreier p b π b, (G.O_eq _).2 (hasBoundedCoeffs_root b)⟩ : G.O) =
        G.u b ^ p - algebraMap P G.O (π ^ (p - 1)) * G.u b := by
      apply Subtype.ext
      simp [artinSchreier, G.u_eq, algebraMap_powerSeries]
    rw [this, map_sub, map_mul, map_pow]
    simp only [const, map_pow]
  · congr 1
    apply Subtype.ext
    simp [artinSchreier, hb, G.u_eq]

lemma taylor_root [PerfectRing P p] (hσ : Signature G (artinSchreier p a π) σ) (b : Fin j) :
    G.taylor (σ (G.ψ (G.u b))) - C (σ (G.ψ (G.u b))) = artinSchreier p a (const G π) b := by
  have := charP_field G
  have := charP_powerSeries (j := j) (E := G.E) (p := p)
  rw [automorphism_unit_root hσ b]
  unfold artinSchreier
  split_ifs with hb
  · subst hb
    rw [map_sub, map_mul, map_pow, map_pow, taylor_constant, G.taylor_unit, add_pow_char]
    simp only [map_sub, map_mul, map_pow]
    ring
  · rw [G.taylor_unit]
    ring

lemma difference_automorphism_root [PerfectRing P p] (hσ : Signature G (artinSchreier p a π) σ) (y : G.E) :
    delta G a (σ y) = σ (delta G a y) * -(const G π ^ (p - 1)) := by
  classical
  rw [formalDerivative_apply_self, taylor_automorphism σ y, linearPart_subst]
  · simp only [taylor_root hσ, coeff_linearPart_root, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, coeff_map, formalDerivative_apply_self]
  · intro m
    rw [taylor_root hσ]
    exact root_constantCoeff_eq_zero a _ m

lemma linearIndependent_root [PerfectRing P p] (hσ : Signature G (artinSchreier p a π) σ) (hπ : ‖π‖ < 1) :
    ∀ n, n ≤ p → ∀ d : ℕ → G.E, (∀ i, d i ∈ σ.fieldRange) →
      ∑ i ∈ Finset.range n, d i * G.ψ (G.u a) ^ i = 0 → ∀ i < n, d i = 0 := by
  have := charP_field G
  have hcst : σ (const G π) = const G π := automorphism_constant hσ.2 π
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  refine linearIndependent (δ := delta G a) (r := ‖π‖ ^ (p - 1)) (difference_mul a) (difference_unit a) ?_ ?_ (by positivity)
    (pow_lt_one₀ (norm_nonneg _) hπ hp1) (norm_unit_le G a)
  · rintro s ⟨y, rfl⟩
    rw [difference_automorphism_root hσ]
    exact ⟨delta G a y * -(const G π ^ (p - 1)), by rw [map_mul, map_neg, map_pow, hcst]⟩
  · rintro s ⟨y, rfl⟩
    rw [difference_automorphism_root hσ, norm_mul, norm_neg, norm_pow, norm_constant, hσ.1, hσ.1, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_difference_le a y) (by positivity)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.DifferenceSignature
