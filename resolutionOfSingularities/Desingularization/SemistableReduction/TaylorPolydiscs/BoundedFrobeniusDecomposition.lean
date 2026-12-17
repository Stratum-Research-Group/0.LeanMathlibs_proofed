import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorExpansionExistence
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

omit [IsUltrametricDist P] in
lemma norm_iterateFrobeniusEquiv_symm_le (N : ℕ) (c : P) : ‖(iterateFrobeniusEquiv P p N).symm c‖ ≤ max 1 ‖c‖ := by
  have hy : ((iterateFrobeniusEquiv P p N).symm c) ^ p ^ N = c :=
    (iterateFrobeniusEquiv P p N).apply_symm_apply c
  rcases le_or_gt ‖(iterateFrobeniusEquiv P p N).symm c‖ 1 with h | h
  · exact le_trans h (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    conv_rhs => rw [← hy]
    rw [norm_pow]
    exact le_self_pow₀ h.le (pow_ne_zero _ hp.out.ne_zero)

omit [IsUltrametricDist P] in
lemma isBdd_rootOfCongruentPart (N : ℕ) (I : Fin j →₀ ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rootOfCongruentPart p N I f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun K => ?_⟩
  rw [rootOfCongruentPart, coeff_map]
  exact le_trans (norm_iterateFrobeniusEquiv_symm_le N _) (max_le_max le_rfl (by rw [coeff_congruentPart]; exact hC _))

noncomputable def boundedX (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] :
    Fin j → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := fun i => ⟨X i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i⟩

noncomputable def boundedFrobeniusDecomposition (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : MvPolynomial (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  ∑ I ∈ exponentBox j (p ^ N), MvPolynomial.monomial I (⟨rootOfCongruentPart p N I f, isBdd_rootOfCongruentPart N I f.2⟩ ^ p ^ N)

lemma map_boundedFrobeniusDecomposition (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    MvPolynomial.map (boundedInclusion j P) (boundedFrobeniusDecomposition p N f) = frobeniusDecomposition p N f := by
  simp only [boundedFrobeniusDecomposition, frobeniusDecomposition, map_sum, MvPolynomial.map_monomial, map_pow]
  rfl

omit [Fact p.Prime] [CharP P p] [PerfectRing P p] in
lemma boundedInclusion_aeval (F : MvPolynomial (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) :
    boundedInclusion j P (MvPolynomial.aeval (boundedX j P) F) =
      MvPolynomial.aeval (fun i => (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (MvPolynomial.map (boundedInclusion j P) F) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map]
  have h1 : (boundedInclusion j P).comp (algebraMap (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) =
      (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).comp (boundedInclusion j P) := by
    ext x; simp
  rw [h1]; rfl

lemma isPowerCoeffDecomposition_boundedFrobeniusDecomposition (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : IsPowerCoeffDecomposition p (boundedX j P) N f (boundedFrobeniusDecomposition p N f) := by
  classical
  constructor
  · intro K
    rw [boundedFrobeniusDecomposition, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  · apply Subtype.ext
    show boundedInclusion j P (MvPolynomial.aeval (boundedX j P) (boundedFrobeniusDecomposition p N f)) = boundedInclusion j P f
    rw [boundedInclusion_aeval, map_boundedFrobeniusDecomposition]; exact (isPowerCoeffDecomposition_frobeniusDecomposition N f.1).2

lemma mk_pderiv_eq_aeval_boundedFrobeniusDecomposition (N : ℕ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (i : Fin j) :
    (⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hg i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =
      MvPolynomial.aeval (boundedX j P) (MvPolynomial.pderiv i (boundedFrobeniusDecomposition p (N + 1) ⟨g, hg⟩)) := by
  apply Subtype.ext
  show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv i g = boundedInclusion j P (MvPolynomial.aeval (boundedX j P) (MvPolynomial.pderiv i (boundedFrobeniusDecomposition p (N + 1) ⟨g, hg⟩)))
  rw [boundedInclusion_aeval, ← MvPolynomial.pderiv_map, map_boundedFrobeniusDecomposition]
  exact pderiv_eq_aeval_pderiv_frobeniusDecomposition N g i

omit [PerfectRing P p] in
lemma charP_bounded : CharP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) p :=
  charP_of_injective_ringHom (algebraMap P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)).injective p

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eq_of_map_boundedInclusion_eq {a b : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)} (h : map (boundedInclusion j P) a = map (boundedInclusion j P) b) :
    a = b := by
  refine MvPowerSeries.ext fun K => Subtype.ext ?_
  have := congrArg (coeff K) h
  simpa [coeff_map] using this

noncomputable def boundedMapIsometry (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ((MvPowerSeries.map (g : P →+* P)).comp (boundedInclusion j P)).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun f => by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun I => by
      show ‖coeff I (map (g : P →+* P) f.1)‖ ≤ C
      rw [coeff_map]; exact le_of_eq_of_le (hg _) (hC I)⟩

lemma boundedInclusion_boundedMapIsometry (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    boundedInclusion j P (boundedMapIsometry g hg f) = map (g : P →+* P) f.1 := rfl

variable [CompleteSpace P]

noncomputable def boundedComp {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1).toRingHom).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) fun f =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2

lemma boundedInclusion_boundedComp {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : boundedInclusion j P (boundedComp hτ hρ0 hρ1 f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f.1 := rfl

end

lemma constantCoeff_comp_eq_evalAt {j : ℕ} {P : Type u} [NormedField P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

end Desingularization.SemistableReduction.UniversalPolydiscs.FrobeniusDecomposition
