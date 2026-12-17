import Desingularization.SemistableReduction.LevelSubgroups.FramePowerSeriesEvaluation
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (B : FormalGaFlow U)

omit [Algebra k P] [CharP P p] in
lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_evalFrame_sub_lt_one_of_map_residue_eq {G G' : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')}
    (h : map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G = map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G') :
    ‖(evalFrame U G : P) - evalFrame U G'‖ < 1 := by
  have := norm_evalFrame_lt_one_of_map_residue_eq_zero (U := U) (G - G') (by rw [map_sub, h, sub_self])
  rwa [map_sub, AddSubgroupClass.coe_sub] at this

lemma map_subtype_lifts_map_residue (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K').subtype G : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G) :=
  fun I => ⟨G.coeff I, by rw [MvPolynomial.coeff_coe, coeff_map]; rfl, by rw [coeff_map]⟩

lemma evalCoeffField_map_subtype (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    evalCoeffField U.K' U.x (map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K').subtype G) = evalFrame U G := by
  rw [evalCoeffField, eval₂_map, coe_evalFrame]; rfl

lemma exists_integers_lift_of_lifts {G : MvPolynomial (Fin U.M) U.K'} {Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb) :
    ∃ G₀ : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K').subtype G₀ = G ∧
      map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G₀ = Gb := by
  classical
  choose a ha1 ha2 using h
  refine ⟨∑ β ∈ G.support, monomial β (a β), ?_, ?_⟩
  all_goals
    ext γ
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    have h1 := ha1 γ
    have h2 := ha2 γ
    rw [MvPolynomial.coeff_coe] at h1
  · split_ifs with hγ
    · exact congrArg Subtype.val h1
    · push Not at hγ; rw [hγ]; rfl
  · split_ifs with hγ
    · exact h2
    · push Not at hγ
      have : a γ = 0 := Subtype.ext (by rw [h1, hγ]; rfl)
      rw [← h2, this, map_zero]

lemma map_residue_mem_residueIdeal_iff (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G ∈ U.I ↔ ‖(evalFrame U G : P)‖ < 1 := by
  rw [U.I_eq]
  constructor
  · rintro ⟨G', hred, hG'⟩
    obtain ⟨G₁, rfl, h₁⟩ := exists_integers_lift_of_lifts hred
    rw [evalCoeffField_map_subtype] at hG'
    have := norm_evalFrame_sub_lt_one_of_map_residue_eq (U := U) (G := G) (G' := G₁) h₁.symm
    calc ‖(evalFrame U G : P)‖ = ‖((evalFrame U G : P) - evalFrame U G₁) + evalFrame U G₁‖ := by rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt this hG'
  · intro h
    exact ⟨_, map_subtype_lifts_map_residue G, by rwa [evalCoeffField_map_subtype]⟩

section
variable (N : ℕ)

def reducedKernelSet : Set (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
  {Gb | ∃ G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K'), map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G = Gb ∧
    ∃ y ∈ kernelSubring B N, ‖(evalFrame U G : P) - y‖ < 1}

lemma algebraMap_mem_reducedKernelSet (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
    (r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') _ r ∈ reducedKernelSet B N := by
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨y, hy, hoy⟩ := hι o
  refine ⟨C o, by rw [map_C]; rfl, y, hy, ?_⟩
  rw [coe_evalFrame, eval₂_C]; exact hoy

lemma mul_mem_reducedKernelSet {a b : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')} (ha : a ∈ reducedKernelSet B N)
    (hb : b ∈ reducedKernelSet B N) :
    a * b ∈ reducedKernelSet B N := by
  obtain ⟨G, rfl, y, hy, hGy⟩ := ha
  obtain ⟨G', rfl, y', hy', hGy'⟩ := hb
  refine ⟨G * G', by rw [map_mul], y * y', mul_mem hy hy', ?_⟩
  have hy'1 : ‖y'‖ ≤ 1 := by
    calc ‖y'‖ = ‖(evalFrame U G' : P) - ((evalFrame U G' : P) - y')‖ := by rw [sub_sub_cancel]
      _ ≤ max _ _ := norm_sub_le_max _ _
      _ ≤ 1 := max_le (norm_evalFrame_le_one G') hGy'.le
  have e : (evalFrame U (G * G') : P) - y * y' =
      (evalFrame U G : P) * ((evalFrame U G' : P) - y') + ((evalFrame U G : P) - y) * y' := by
    rw [map_mul, MulMemClass.coe_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc _ ≤ 1 * ‖(evalFrame U G' : P) - y'‖ :=
          mul_le_mul_of_nonneg_right (norm_evalFrame_le_one G) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hGy'
  · rw [norm_mul]
    calc _ ≤ ‖(evalFrame U G : P) - y‖ * 1 := mul_le_mul_of_nonneg_left hy'1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hGy

lemma add_mem_reducedKernelSet {a b : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')} (ha : a ∈ reducedKernelSet B N)
    (hb : b ∈ reducedKernelSet B N) :
    a + b ∈ reducedKernelSet B N := by
  obtain ⟨G, rfl, y, hy, hGy⟩ := ha
  obtain ⟨G', rfl, y', hy', hGy'⟩ := hb
  refine ⟨G + G', by rw [map_add], y + y', add_mem hy hy', ?_⟩
  rw [map_add, AddMemClass.coe_add, add_sub_add_comm]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hGy hGy')

def reducedKernelSubalgebra (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1) :
    Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) where
  carrier := reducedKernelSet B N
  mul_mem' := mul_mem_reducedKernelSet B N
  add_mem' := add_mem_reducedKernelSet B N
  algebraMap_mem' := algebraMap_mem_reducedKernelSet B N hι

lemma map_residue_mem_reducedKernelSubalgebra_iff (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
    (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G ∈ reducedKernelSubalgebra B N hι ↔
      ∃ y ∈ kernelSubring B N, ‖(evalFrame U G : P) - y‖ < 1 := by
  constructor
  · rintro ⟨G₁, h₁, y, hy, hG₁⟩
    refine ⟨y, hy, ?_⟩
    have := norm_evalFrame_sub_lt_one_of_map_residue_eq (U := U) (G := G) (G' := G₁) h₁.symm
    calc ‖(evalFrame U G : P) - y‖ = ‖((evalFrame U G : P) - evalFrame U G₁) + ((evalFrame U G₁ : P) - y)‖ := by ring_nf
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt this hG₁
  · rintro ⟨y, hy, h⟩; exact ⟨G, rfl, y, hy, h⟩

lemma mem_reducedKernelSubalgebra_of_mem_residueIdeal (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
    (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hG : G ∈ U.I) : G ∈ reducedKernelSubalgebra B N hι := by
  obtain ⟨G₀, rfl⟩ := map_surjective _ (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) G
  rw [map_residue_mem_residueIdeal_iff] at hG
  exact (map_residue_mem_reducedKernelSubalgebra_iff B N hι G₀).2 ⟨0, zero_mem _, by rwa [sub_zero]⟩

lemma mem_reducedKernelSubalgebra_iff_exists_lift (hι : ∀ o : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K', ∃ y ∈ kernelSubring B N, ‖integersSubtype U.K' o - y‖ < 1)
    (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) : Gb ∈ reducedKernelSubalgebra B N hι ↔
    ∃ G : MvPolynomial (Fin U.M) U.K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
      ∃ y ∈ kernelSubring B N, ‖evalCoeffField U.K' U.x G - y‖ < 1 := by
  constructor
  · rintro ⟨G₀, rfl, y, hy, h⟩
    exact ⟨_, map_subtype_lifts_map_residue G₀, y, hy, by rwa [evalCoeffField_map_subtype]⟩
  · rintro ⟨G, hred, y, hy, h⟩
    obtain ⟨G₀, rfl, rfl⟩ := exists_integers_lift_of_lifts hred
    exact ⟨G₀, rfl, y, hy, by rwa [← evalCoeffField_map_subtype]⟩

end

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
