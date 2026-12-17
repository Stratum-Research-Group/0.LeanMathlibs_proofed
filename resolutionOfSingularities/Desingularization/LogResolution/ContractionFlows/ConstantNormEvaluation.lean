import Desingularization.LogResolution.ContractionFlows.VisibleFlows
import Desingularization.CompleteValuedFields.FormalPartialDerivComp
import Desingularization.CompleteValuedFields.TranslateSubst
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
open Set
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type}

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

lemma norm_eq_of_sub_lt {x y : P} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  have h2 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  rw [norm_sub_rev] at h2
  have a1 : ‖x‖ ≤ ‖y‖ := h1.trans (max_le h.le le_rfl)
  have a2 : ‖y‖ ≤ ‖x‖ := by
    rcases le_max_iff.1 h2 with h5 | h5
    · linarith
    · exact h5
  exact le_antisymm a1 a2

lemma norm_evalTsum_sub_constantCoeff_le [CompleteSpace P] {a : σ → P} {ρ : ℝ} [LinearOrder σ] [Finite σ]
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) (ha1 : ∀ m, ‖a m‖ < 1) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ I, I ≠ 0 → ‖coeff I f‖ ≤ c) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f‖ ≤ c * ρ := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha1 hf).tsum_eq_add_tsum_ite 0]
  have h0 : coeff 0 f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a 0 = constantCoeff f := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  rw [h0, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hc0 hρ0) fun I => ?_
  split_ifs with hI
  · simp only [norm_zero]; positivity
  · rw [norm_mul]
    have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha I
    have h2 : ρ ^ I.degree ≤ ρ :=
      pow_le_of_le_one hρ0 hρ1 (fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h))
    exact mul_le_mul (hc I hI) (h1.trans h2) (norm_nonneg _) hc0

lemma norm_evalTsum_of_hasConstantNorm [CompleteSpace P] {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f)
    {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hpos : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1.le hρ ha ⟨_, hf.2⟩ (norm_nonneg _) (fun I _ => hf.2 I)
  refine norm_eq_of_sub_lt (lt_of_le_of_lt this ?_)
  nlinarith

lemma constantCoeff_comp {j : ℕ} (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; congr 1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma norm_apply_of_trivialOnGraded {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) :
    ∀ x, ‖g x‖ = ‖x‖ := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_sub_lt (hg x hx)

end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

abbrev baseEmbedding (hj : j ≤ n) : Fin j ↪ Fin n := Fin.castLEEmb hj

lemma baseEmbedding_apply (hj : j ≤ n) (m : Fin j) : baseEmbedding hj m = Fin.castLE hj m := rfl

lemma baseToAll_eq_rename (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : DeckTransformations.baseToAll hj f = rename (baseEmbedding hj) f := by
  rw [rename_eq_subst]; rfl

lemma fiberCoeff_zero (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : DeckTransformations.fiberCoeff hj f 0 = killCompl (baseEmbedding hj) f := by
  ext J
  rw [coeff_killCompl]
  show coeff _ f = _
  rw [Finsupp.mapDomain_zero, add_zero, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma exists_embDomain_baseEmbedding_eq (hj : j ≤ n) {I : Fin n →₀ ℕ} (hI : ∀ m ∈ I.support, (m : ℕ) < j) :
    ∃ I' : Fin j →₀ ℕ, Finsupp.embDomain (baseEmbedding hj) I' = I := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun m => I (baseEmbedding hj m), ?_⟩
  ext x
  by_cases hx : (x : ℕ) < j
  · have hx' : x = baseEmbedding hj ⟨x, hx⟩ := Fin.ext rfl
    rw [hx', Finsupp.embDomain_apply_self]; rfl
  · rw [Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hx (hI x (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨y, rfl⟩; exact hx y.2

lemma lt_of_mem_support_embDomain_baseEmbedding (hj : j ≤ n) (I' : Fin j →₀ ℕ) {m : Fin n}
    (hm : m ∈ (Finsupp.embDomain (baseEmbedding hj) I').support) : (m : ℕ) < j := by
  rw [Finsupp.support_embDomain] at hm
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hm
  exact y.2

lemma rename_killCompl_of_varsSubset (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) :
    rename (baseEmbedding hj) (killCompl (baseEmbedding hj) f) = f := by
  ext I
  by_cases hI : ∀ m ∈ I.support, (m : ℕ) < j
  · obtain ⟨I', rfl⟩ := exists_embDomain_baseEmbedding_eq hj hI
    rw [coeff_embDomain_rename, coeff_killCompl]
  · push Not at hI
    obtain ⟨m, hm, hmj⟩ := hI
    have h0 : coeff I f = 0 := by
      by_contra h
      exact (not_lt.2 hmj) (hf I h m hm)
    rw [h0, coeff_rename_eq_zero]
    rintro ⟨I', hI'⟩
    rw [← Finsupp.embDomain_eq_mapDomain] at hI'
    subst hI'
    exact (not_lt.2 hmj) (lt_of_mem_support_embDomain_baseEmbedding hj I' hm)

lemma coeff_formalPartialDeriv {σ : Type} (b : σ) (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) f := rfl

lemma formalPartialDeriv_killCompl (hj : j ≤ n) (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (killCompl (baseEmbedding hj) f) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (baseEmbedding hj b) f) := by
  ext I
  rw [coeff_formalPartialDeriv, coeff_killCompl, coeff_killCompl, coeff_formalPartialDeriv, Finsupp.embDomain_add,
    Finsupp.embDomain_single, Finsupp.embDomain_apply_self]

lemma formalPartialDeriv_eq_zero_of_varsSubset {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} f) {b : Fin n}
    (hb : ¬ (b : ℕ) < j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f = 0 := by
  ext I
  rw [coeff_formalPartialDeriv, map_zero]
  have : coeff (I + Finsupp.single b 1) f = 0 := by
    by_contra h
    exact hb (hf _ h b (by simp [Finsupp.mem_support_iff]))
  rw [this, mul_zero]

lemma constantCoeff_killCompl (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    constantCoeff (killCompl (baseEmbedding hj) f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

lemma hasConstantNorm_killCompl (hj : j ≤ n) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (killCompl (baseEmbedding hj) f) := by
  refine ⟨by rw [constantCoeff_killCompl]; exact hf.1, fun I => ?_⟩
  rw [constantCoeff_killCompl, coeff_killCompl]
  exact hf.2 _

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasConstantNorm_left_of_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (f * g)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f := by
  have hc : constantCoeff (f * g) = constantCoeff f * constantCoeff g := map_mul _ _ _
  have hf0 : constantCoeff f ≠ 0 := fun h0 => h.1 (by rw [hc, h0, zero_mul])
  have hg0 : constantCoeff g ≠ 0 := fun h0 => h.1 (by rw [hc, h0, mul_zero])
  refine ⟨hf0, fun I => ?_⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (f * g) ≤ ‖constantCoeff f‖ * ‖constantCoeff g‖ := by
    rw [← norm_mul, ← hc]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) h.2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hf hg] at h1
  have h2 : ‖constantCoeff g‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg 0
  have hgpos : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg0
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ ‖constantCoeff f‖ := by
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_right hlt (lt_of_lt_of_le hgpos h2)
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f, norm_nonneg (constantCoeff f)]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I).trans h3

lemma hasBoundedCoeffs_det {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hA : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a b)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A.det := by
  let M : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := Matrix.of fun a b => ⟨A a b, hA a b⟩
  have h1 : A.det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]; exact (M.det).2

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
