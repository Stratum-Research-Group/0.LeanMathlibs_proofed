import Desingularization.LogResolution.IsometricExtensions.AutomorphismGroupInverse
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

section
variable {P : Type u} [Field P]

lemma coeff_sum_C_mul_X_pow {j : ℕ} (v : Fin j → P) (l0 : Fin j) :
    (∑ l : Fin j, Polynomial.C (v l) * Polynomial.X ^ (l : ℕ)).coeff l0 = v l0 := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l0]
  · simp
  · intro l _ hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun h => hl (Fin.ext h.symm)
  · simp

lemma exists_linear_sum_ne_zero [Infinite P] {j : ℕ} (V : Finset (Fin j → P)) (hV : ∀ v ∈ V, v ≠ 0) :
    ∃ ℓ : Fin j → P, ∀ v ∈ V, ∑ l, ℓ l * v l ≠ 0 := by
  classical
  let q : (Fin j → P) → Polynomial P :=
    fun v => ∑ l : Fin j, Polynomial.C (v l) * Polynomial.X ^ (l : ℕ)
  have hq : ∀ v ∈ V, q v ≠ 0 := by
    intro v hv h0
    apply hV v hv
    funext l
    have := coeff_sum_C_mul_X_pow v l
    simp only [q] at h0
    rw [h0, Polynomial.coeff_zero] at this
    exact this.symm
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V.biUnion fun v => (q v).roots.toFinset)
  refine ⟨fun l => t ^ (l : ℕ), fun v hv h0 => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨v, hv, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq v hv), Polynomial.IsRoot.def]
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_coe (p : MvPolynomial (Fin j) P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  refine ⟨∑ I ∈ p.support, ‖p.coeff I‖, fun I => ?_⟩
  rw [MvPolynomial.coeff_coe]
  by_cases hI : I ∈ p.support
  · exact Finset.single_le_sum (f := fun I => ‖p.coeff I‖) (fun _ _ => norm_nonneg _) hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

variable [CompleteSpace P]

lemma evalTsum_prod {ι : Type*} [DecidableEq ι] {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (s : Finset ι)
    (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (∏ i ∈ s, F i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum x (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (h a (Finset.mem_insert_self a s))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod s F fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma comp_prod {ι : Type*} [DecidableEq ι] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) (s : Finset ι)
    (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∏ i ∈ s, F i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F i) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hτ (inOpenUnitPolydisc_zero (P := P))
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ' h0 h1 (h a (Finset.mem_insert_self a s))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod s F fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma mapPoint_idTuple (x : Fin j → P) : mapPoint idTuple x = x := by funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X x m

theorem exists_comp_invariant_evalTsum_ne_of_not_mem [Infinite P] (hinv : ExistsInverseOfIsAut.{u}) {Δ Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}
    (hΔ : IsFreeAutGroup Δ ρ) (hΓΔ : Γ ⊆ Δ) (hΓ : IsFreeAutGroup Γ ρ) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : σ ∈ Δ)
    (hσΓ : σ ∉ Γ) :
    ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f ∧ (∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f = f) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ 0) f ≠ Desingularization.NonarchimedeanAnalysis.evalTsum 0 f := by
  classical
  have hadσ := isIntegralConstantCoeffLtOne_of_mem hΔ hσ
  set c := mapPoint σ 0 with hc
  have hne : ∀ γ ∈ Γ, mapPoint γ 0 ≠ c := by
    intro γ hγ heq
    obtain ⟨γi, hγi, h1, h2⟩ := exists_inverse_mem hinv hΓ hγ
    have hadγ := isIntegralConstantCoeffLtOne_of_mem hΓ hγ
    have hadγi := isIntegralConstantCoeffLtOne_of_mem hΓ hγi
    have hδ : comp σ γi ∈ Δ := comp_mem hΔ hσ (hΓΔ hγi)
    have h0 : ∀ m, constantCoeff (comp σ γi m) = 0 := by
      intro m
      have e : mapPoint (comp σ γi) 0 = 0 := by
        rw [mapPoint_comp hadσ hadγi inOpenUnitPolydisc_zero, ← hc, ← heq, ← mapPoint_comp hadγ hadγi inOpenUnitPolydisc_zero, h1,
          mapPoint_idTuple]
      have := congrFun e m
      rwa [mapPoint_zero] at this
    have hid : comp σ γi = idTuple := hΔ.free _ hδ h0
    apply hσΓ
    have : σ = γ := by
      have e := comp_assoc hadσ hadγi hadγ
      rw [h2, comp_idTuple] at e
      rw [e, hid, idTuple_comp]
    rw [this]; exact hγ
  set S := hΓ.fin.toFinset with hS
  obtain ⟨ℓ, hℓ⟩ := exists_linear_sum_ne_zero (S.image fun γ => fun l => mapPoint γ 0 l - c l) (by
    intro v hv h0
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hv
    apply hne γ (hΓ.fin.mem_toFinset.1 hγ)
    funext l; have := congrFun h0 l; simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this)
  set φp : MvPolynomial (Fin j) P :=
    ∑ l, MvPolynomial.C (ℓ l) * (MvPolynomial.X l - MvPolynomial.C (c l)) with hφp
  set φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (φp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hφ
  have hφb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs φ := hasBoundedCoeffs_coe φp
  have hφv : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum x φ = ∑ l, ℓ l * (x l - c l) := fun x => by
    rw [hφ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; simp [hφp, map_sum]
  have hb : ∀ γ ∈ S, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ φ) := fun γ hγ =>
    hasBoundedCoeffs_comp (isIntegralConstantCoeffLtOne_of_mem hΓ (hΓ.fin.mem_toFinset.1 hγ)) hφb
  refine ⟨∏ γ ∈ S, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ φ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ hb, ?_, ?_⟩
  · intro γ' hγ'
    have had' := isIntegralConstantCoeffLtOne_of_mem hΓ hγ'
    obtain ⟨γ'i, hγ'i, h1, h2⟩ := exists_inverse_mem hinv hΓ hγ'
    rw [comp_prod had' S _ hb]
    refine Finset.prod_nbij' (fun γ => comp γ' γ) (fun γ => comp γ'i γ) ?_ ?_ ?_ ?_ ?_
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ ⊢
      exact comp_mem hΓ hγ' hγ
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ ⊢
      exact comp_mem hΓ hγ'i hγ
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      show comp γ'i (comp γ' γ) = γ
      rw [comp_assoc (isIntegralConstantCoeffLtOne_of_mem hΓ hγ'i) had' (isIntegralConstantCoeffLtOne_of_mem hΓ hγ), h2, idTuple_comp]
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      show comp γ' (comp γ'i γ) = γ
      rw [comp_assoc had' (isIntegralConstantCoeffLtOne_of_mem hΓ hγ'i) (isIntegralConstantCoeffLtOne_of_mem hΓ hγ), h1, idTuple_comp]
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      exact comp_comp_of_hasBoundedCoeffs had' (isIntegralConstantCoeffLtOne_of_mem hΓ hγ) hφb
  · have hcD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c := inOpenUnitPolydisc_mapPoint hadσ inOpenUnitPolydisc_zero
    rw [evalTsum_prod hcD S _ hb, evalTsum_prod inOpenUnitPolydisc_zero S _ hb]
    have hidS : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ S := hΓ.fin.mem_toFinset.2 hΓ.one
    rw [Finset.prod_eq_zero hidS (by rw [evalTsum_comp isIntegralConstantCoeffLtOne_idTuple hcD hφb, mapPoint_idTuple, hφv]; simp)]
    refine (Finset.prod_ne_zero_iff.2 fun γ hγ => ?_).symm
    rw [evalTsum_comp (isIntegralConstantCoeffLtOne_of_mem hΓ (hΓ.fin.mem_toFinset.1 hγ)) inOpenUnitPolydisc_zero hφb, hφv]
    exact hℓ _ (Finset.mem_image_of_mem _ hγ)

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement
