import Desingularization.LogResolution.IsometricExtensions.BlockTriangularDeterminant
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_eq_of_norm_sub_lt {x y : P} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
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

lemma norm_apply_of_trivialOnGraded {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem isLargeValuedField_of_isometry {k Q : Type u} [Field k] [Algebra k P] [NormedField Q]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (hac : IsAlgClosed Q)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) :
    @IsLargeValuedField k Q _ _ (i.comp (algebraMap k P)).toAlgebra := by
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  obtain ⟨S, hS, hG⟩ := hP.unc
  refine ⟨hac, hsph, honto, fun c hc => ?_, ?_⟩
  · show ‖i (algebraMap k P c)‖ = 1
    rw [hi]; exact hP.triv c hc
  · let e := Equiv.Set.image i S i.injective
    refine ⟨i '' S, fun h => hS ?_, fun G hG0 => ?_⟩
    · haveI := h.to_subtype
      exact Set.countable_coe_iff.1 e.injective.countable
    · have hG' : MvPolynomial.rename e.symm G ≠ 0 := by
        intro h0
        apply hG0
        exact MvPolynomial.rename_injective _ e.symm.injective (by rw [h0, map_zero])
      have h1 := hG _ hG'
      have h2 : i (MvPolynomial.aeval (Subtype.val : S → P) (MvPolynomial.rename e.symm G)) =
          MvPolynomial.aeval (Subtype.val : (i '' S : Set Q) → Q) G := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_rename,
          MvPolynomial.aeval_def]
        congr 1
        funext x
        show i ((e.symm x : S) : P) = x
        have hx := congrArg Subtype.val (e.apply_symm_apply x)
        rw [Equiv.Set.image_apply] at hx
        exact hx
      rw [← h2, hi, h1]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [coeff_single_one_eq_constantCoeff_formalPartialDeriv]

lemma evalTsum_jacobian [CompleteSpace P] (F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F x))
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = (Matrix.of fun x b => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x))).det := by
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun x b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF x) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha M.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

end

section
variable {n j : ℕ} (hj : j ≤ n) {P : Type u} [NormedField P]

lemma coeff_single_killCompl_baseEmbedding (f : MvPowerSeries (Fin n) P) (b : Fin j) :
    coeff (Finsupp.single b 1) (killCompl (baseEmbedding hj) f) = coeff (Finsupp.single (baseEmbedding hj b) 1) f := by
  rw [coeff_killCompl, Finsupp.embDomain_single]

lemma constantCoeff_killCompl (f : MvPowerSeries (Fin n) P) :
    constantCoeff (killCompl (baseEmbedding hj) f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

lemma coeff_single_rename_baseEmbedding (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (b : Fin n) :
    coeff (Finsupp.single b 1) (rename (baseEmbedding hj) f) =
      if h : (b : ℕ) < j then coeff (Finsupp.single ⟨b, h⟩ 1) f else 0 := by
  split_ifs with h
  · have hb : b = baseEmbedding hj ⟨b, h⟩ := rfl
    have hB : IsBaseExponent (j := j) (Finsupp.single b 1) := by
      intro x hx
      rw [Finsupp.single_apply, if_neg]
      rintro rfl; omega
    rw [coeff_rename_of_isBaseExponent hj _ hB]
    have hu : baseExponent hj (Finsupp.single b 1) = Finsupp.single ⟨b, h⟩ 1 := by
      conv_lhs => rw [hb]
      exact baseExponent_single hj _ 1
    rw [hu]
  · apply coeff_rename_of_not_isBaseExponent hj
    intro hB
    have hb := hB b (not_lt.1 h)
    simp at hb

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
