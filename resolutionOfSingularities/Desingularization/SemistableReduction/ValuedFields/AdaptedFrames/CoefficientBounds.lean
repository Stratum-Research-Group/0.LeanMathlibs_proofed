import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeriesEvaluation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

omit [Algebra k P] [CharP P p] in
lemma norm_sub_ne (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_evaluation_sub_lt {G G' : MvPolynomial (Fin U.M) (stalk U.K')}
    (h : map (IsLocalRing.residue (stalk U.K')) G = map (IsLocalRing.residue (stalk U.K')) G') :
    ‖(algebraEvaluation U G : P) - algebraEvaluation U G'‖ < 1 := by
  have := norm_evaluation_lt_of_reduction (U := U) (G - G') (by rw [map_sub, h, sub_self])
  rwa [map_sub, AddSubgroupClass.coe_sub] at this

lemma reduction_of_mem_integers (G : MvPolynomial (Fin U.M) (stalk U.K')) :
    reduction ((map (stalk U.K').subtype G : MvPolynomial (Fin U.M) U.K') : MvPowerSeries (Fin U.M) U.K')
      (map (IsLocalRing.residue (stalk U.K')) G) :=
  fun I => ⟨G.coeff I, by rw [MvPolynomial.coeff_coe, coeff_map]; rfl, by rw [coeff_map]⟩

lemma evaluation_of_mem_integers (G : MvPolynomial (Fin U.M) (stalk U.K')) :
    evalAtField U.K' U.x (map (stalk U.K').subtype G) = algebraEvaluation U G := by
  rw [evalAtField, eval₂_map, evaluation_coe]; rfl

lemma lift_of_reduction {G : MvPolynomial (Fin U.M) U.K'} {Gb : MvPolynomial (Fin U.M) (residue U.K')}
    (h : reduction (G : MvPowerSeries (Fin U.M) U.K') Gb) :
    ∃ G₀ : MvPolynomial (Fin U.M) (stalk U.K'), map (stalk U.K').subtype G₀ = G ∧
      map (IsLocalRing.residue (stalk U.K')) G₀ = Gb := by
  classical
  choose a ha1 ha2 using h
  refine ⟨∑ β ∈ G.support, MvPolynomial.monomial β (a β), ?_, ?_⟩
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

lemma mem_ideal_iff (G : MvPolynomial (Fin U.M) (stalk U.K')) :
    map (IsLocalRing.residue (stalk U.K')) G ∈ U.I ↔ ‖(algebraEvaluation U G : P)‖ < 1 := by
  rw [U.I_eq]
  constructor
  · rintro ⟨G', hred, hG'⟩
    obtain ⟨G₁, rfl, h₁⟩ := lift_of_reduction hred
    rw [evaluation_of_mem_integers] at hG'
    have := norm_evaluation_sub_lt (U := U) (G := G) (G' := G₁) h₁.symm
    calc ‖(algebraEvaluation U G : P)‖ = ‖((algebraEvaluation U G : P) - algebraEvaluation U G₁) + algebraEvaluation U G₁‖ := by rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt this hG'
  · intro h
    exact ⟨_, reduction_of_mem_integers G, by rwa [evaluation_of_mem_integers]⟩

section
variable (N : ℕ)

def coefficientBoundSet : Set (MvPolynomial (Fin U.M) (residue U.K')) :=
  {Gb | ∃ G : MvPolynomial (Fin U.M) (stalk U.K'), map (IsLocalRing.residue (stalk U.K')) G = Gb ∧
    ∃ y ∈ coefficientSeries B N, ‖(algebraEvaluation U G : P) - y‖ < 1}

lemma algebraMap_mem_closureSet (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
    (r : residue U.K') : algebraMap (residue U.K') _ r ∈ coefficientBoundSet B N := by
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨y, hy, hoy⟩ := hι o
  refine ⟨C o, by rw [map_C]; rfl, y, hy, ?_⟩
  rw [evaluation_coe, eval₂_C]; exact hoy

lemma mul_mem_closureSet {a b : MvPolynomial (Fin U.M) (residue U.K')} (ha : a ∈ coefficientBoundSet B N)
    (hb : b ∈ coefficientBoundSet B N) : a * b ∈ coefficientBoundSet B N := by
  obtain ⟨G, rfl, y, hy, hGy⟩ := ha
  obtain ⟨G', rfl, y', hy', hGy'⟩ := hb
  refine ⟨G * G', by rw [map_mul], y * y', mul_mem hy hy', ?_⟩
  have hy'1 : ‖y'‖ ≤ 1 := by
    calc ‖y'‖ = ‖(algebraEvaluation U G' : P) - ((algebraEvaluation U G' : P) - y')‖ := by rw [sub_sub_cancel]
      _ ≤ max _ _ := norm_sub_ne _ _
      _ ≤ 1 := max_le (norm_evaluation_le_one G') hGy'.le
  have e : (algebraEvaluation U (G * G') : P) - y * y' =
      (algebraEvaluation U G : P) * ((algebraEvaluation U G' : P) - y') + ((algebraEvaluation U G : P) - y) * y' := by
    rw [map_mul, MulMemClass.coe_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc _ ≤ 1 * ‖(algebraEvaluation U G' : P) - y'‖ :=
          mul_le_mul_of_nonneg_right (norm_evaluation_le_one G) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hGy'
  · rw [norm_mul]
    calc _ ≤ ‖(algebraEvaluation U G : P) - y‖ * 1 := mul_le_mul_of_nonneg_left hy'1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hGy

lemma add_mem_closureSet {a b : MvPolynomial (Fin U.M) (residue U.K')} (ha : a ∈ coefficientBoundSet B N)
    (hb : b ∈ coefficientBoundSet B N) : a + b ∈ coefficientBoundSet B N := by
  obtain ⟨G, rfl, y, hy, hGy⟩ := ha
  obtain ⟨G', rfl, y', hy', hGy'⟩ := hb
  refine ⟨G + G', by rw [map_add], y + y', add_mem hy hy', ?_⟩
  rw [map_add, AddMemClass.coe_add, add_sub_add_comm]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hGy hGy')

def coefficientBounds (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1) :
    Subalgebra (residue U.K') (MvPolynomial (Fin U.M) (residue U.K')) where
  carrier := coefficientBoundSet B N
  mul_mem' := mul_mem_closureSet B N
  add_mem' := add_mem_closureSet B N
  algebraMap_mem' := algebraMap_mem_closureSet B N hι

lemma mem_closure_iff (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
    (G : MvPolynomial (Fin U.M) (stalk U.K')) :
    map (IsLocalRing.residue (stalk U.K')) G ∈ coefficientBounds B N hι ↔
      ∃ y ∈ coefficientSeries B N, ‖(algebraEvaluation U G : P) - y‖ < 1 := by
  constructor
  · rintro ⟨G₁, h₁, y, hy, hG₁⟩
    refine ⟨y, hy, ?_⟩
    have := norm_evaluation_sub_lt (U := U) (G := G) (G' := G₁) h₁.symm
    calc ‖(algebraEvaluation U G : P) - y‖ = ‖((algebraEvaluation U G : P) - algebraEvaluation U G₁) + ((algebraEvaluation U G₁ : P) - y)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt this hG₁
  · rintro ⟨y, hy, h⟩; exact ⟨G, rfl, y, hy, h⟩

lemma ideal_le_closure (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
    (G : MvPolynomial (Fin U.M) (residue U.K')) (hG : G ∈ U.I) : G ∈ coefficientBounds B N hι := by
  obtain ⟨G₀, rfl⟩ := map_surjective _ (IsLocalRing.residue_surjective (R := stalk U.K')) G
  rw [mem_ideal_iff] at hG
  exact (mem_closure_iff B N hι G₀).2 ⟨0, zero_mem _, by rwa [sub_zero]⟩

lemma closure_eq_iff (hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1)
    (Gb : MvPolynomial (Fin U.M) (residue U.K')) : Gb ∈ coefficientBounds B N hι ↔
    ∃ G : MvPolynomial (Fin U.M) U.K', reduction (G : MvPowerSeries (Fin U.M) U.K') Gb ∧
      ∃ y ∈ coefficientSeries B N, ‖evalAtField U.K' U.x G - y‖ < 1 := by
  constructor
  · rintro ⟨G₀, rfl, y, hy, h⟩
    exact ⟨_, reduction_of_mem_integers G₀, y, hy, by rwa [evaluation_of_mem_integers]⟩
  · rintro ⟨G, hred, y, hy, h⟩
    obtain ⟨G₀, rfl, rfl⟩ := lift_of_reduction hred
    exact ⟨G₀, rfl, y, hy, by rwa [← evaluation_of_mem_integers]⟩

end

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
