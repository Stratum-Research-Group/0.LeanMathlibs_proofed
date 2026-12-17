import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ValuationRingLift
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

omit [IsUltrametricDist P] in
lemma norm_frobeniusInv_le (N : ℕ) (c : P) : ‖(iterateFrobeniusEquiv P p N).symm c‖ ≤ max 1 ‖c‖ := by
  have hy : ((iterateFrobeniusEquiv P p N).symm c) ^ p ^ N = c :=
    (iterateFrobeniusEquiv P p N).apply_symm_apply c
  rcases le_or_gt ‖(iterateFrobeniusEquiv P p N).symm c‖ 1 with h | h
  · exact le_trans h (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    conv_rhs => rw [← hy]
    rw [norm_pow]
    exact le_self_pow₀ h.le (pow_ne_zero _ hp.out.ne_zero)

omit [IsUltrametricDist P] in
lemma isBounded_root (N : ℕ) (I : Fin j →₀ ℕ) {f : GlobalFrames.series j P} (hf : IsBounded f) : IsBounded (root p N I f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun K => ?_⟩
  rw [root, coeff_map]
  exact le_trans (norm_frobeniusInv_le N _) (max_le_max le_rfl (by rw [coeff_partial]; exact hC _))

noncomputable def ringVariable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Fin j → bounded (Fin j) P := fun i => ⟨X i, hasBoundedCoeffs_X i⟩

noncomputable def ringDecompositionMap (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (f : bounded (Fin j) P) : MvPolynomial (Fin j) (bounded (Fin j) P) :=
  ∑ I ∈ box j (p ^ N), MvPolynomial.monomial I (⟨root p N I f, isBounded_root N I f.2⟩ ^ p ^ N)

lemma map_decomposition_valuationRing (N : ℕ) (f : bounded (Fin j) P) :
    MvPolynomial.map (ringValuation j P) (ringDecompositionMap p N f) = decompositionMap p N f := by
  simp only [ringDecompositionMap, decompositionMap, map_sum, MvPolynomial.map_monomial, map_pow]
  rfl

omit [Fact p.Prime] [CharP P p] [PerfectRing P p] in
lemma toSeries_aeval (F : MvPolynomial (Fin j) (bounded (Fin j) P)) :
    ringValuation j P (MvPolynomial.aeval (ringVariable j P) F) =
      MvPolynomial.aeval (fun i => (X i : GlobalFrames.series j P)) (MvPolynomial.map (ringValuation j P) F) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map]
  have h1 : (ringValuation j P).comp (algebraMap (bounded (Fin j) P) (bounded (Fin j) P)) =
      (algebraMap (GlobalFrames.series j P) (GlobalFrames.series j P)).comp (ringValuation j P) := by
    ext x; simp
  rw [h1]; rfl

lemma quotientDecomposition_valuationRing (N : ℕ) (f : bounded (Fin j) P) : Decomposition p (ringVariable j P) N f (ringDecompositionMap p N f) := by
  classical
  constructor
  · intro K
    rw [ringDecompositionMap, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  · apply Subtype.ext
    show ringValuation j P (MvPolynomial.aeval (ringVariable j P) (ringDecompositionMap p N f)) = ringValuation j P f
    rw [toSeries_aeval, map_decomposition_valuationRing]; exact (decomposition_eq_quotientDecomposition N f.1).2

lemma derivation_valuationRing (N : ℕ) {g : GlobalFrames.series j P} (hg : IsBounded g) (i : Fin j) :
    (⟨pairing i g, isBounded_pderiv hg i⟩ : bounded (Fin j) P) =
      MvPolynomial.aeval (ringVariable j P) (MvPolynomial.pderiv i (ringDecompositionMap p (N + 1) ⟨g, hg⟩)) := by
  apply Subtype.ext
  show pairing i g = ringValuation j P (MvPolynomial.aeval (ringVariable j P) (MvPolynomial.pderiv i (ringDecompositionMap p (N + 1) ⟨g, hg⟩)))
  rw [toSeries_aeval, ← MvPolynomial.pderiv_map, map_decomposition_valuationRing]
  exact pderiv_decomposition N g i

omit [PerfectRing P p] in
lemma charP_boundedSeries : CharP (bounded (Fin j) P) p :=
  charP_of_injective_ringHom (algebraMap P (bounded (Fin j) P)).injective p

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma map_toSeries_injective {a b : MvPowerSeries (Fin j) (bounded (Fin j) P)} (h : map (ringValuation j P) a = map (ringValuation j P) b) :
    a = b := by
  refine MvPowerSeries.ext fun K => Subtype.ext ?_
  have := congrArg (coeff K) h
  simpa [coeff_map] using this

noncomputable def ringMap (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) : bounded (Fin j) P →+* bounded (Fin j) P :=
  ((MvPowerSeries.map (g : P →+* P)).comp (ringValuation j P)).codRestrict (bounded (Fin j) P) fun f => by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun I => by
      show ‖coeff I (map (g : P →+* P) f.1)‖ ≤ C
      rw [coeff_map]; exact le_of_eq_of_le (hg _) (hC I)⟩

lemma toSeries_map (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : bounded (Fin j) P) :
    ringValuation j P (ringMap g hg f) = map (g : P →+* P) f.1 := rfl

variable [CompleteSpace P]

noncomputable def ringComparison {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    bounded (Fin j) P →+* bounded (Fin j) P :=
  ((comparisonHom hτ hρ0 hρ1).toRingHom).codRestrict (bounded (Fin j) P) fun f =>
    hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2

lemma toSeries_comp {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (f : bounded (Fin j) P) : ringValuation j P (ringComparison hτ hρ0 hρ1 f) = GlobalFrames.comparison τ f.1 := rfl

end

lemma constantCoeff_comp {j : ℕ} {P : Type u} [NormedField P] (τ : Fin j → GlobalFrames.series j P)
    (f : GlobalFrames.series j P) : constantCoeff (GlobalFrames.comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, eval_eq_tsum]
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [monomialSet, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood
