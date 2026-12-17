import LargeCharacteristic.LocalInvariant.AdmissibleTheta
import LargeCharacteristic.LocalInvariant.AdmissibleFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing Polynomial

namespace LocalInvariant

section Limit

variable {σ κ : Type*} [Fintype σ] [Field κ]

theorem admissibleIndependence_mem_of_forall {Y : σ → MvPowerSeries σ κ} (hY : IsParameters Y)
    (w : σ → ℝ) (hw0 : ∀ k, 0 ≤ w k) {a : ℝ} {h : MvPowerSeries σ κ}
    (hh : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (wε : σ → ℝ) (hwε : ∀ k, 0 ≤ wε k),
      (∀ k, wε k ≤ w k + ε) ∧ h ∈ (⟨Y, wε, hY, hwε⟩ : Centre σ κ).ideal a) :
    h ∈ (⟨Y, w, hY, hw0⟩ : Centre σ κ).ideal a := by
  classical
  obtain ⟨φ', hφ'⟩ := (isParameters_iff_isStraightenable Y).1 hY
  rw [Centre.mem_ideal_iff _ (φ := φ') hφ']
  intro b hb
  simp only at hb ⊢
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set S : ℝ := ∑ k, (b k : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  set ε : ℝ := min (1 / 2) (δ / (S + 1)) with hε
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨wε, hwε, hle, hmem⟩ := hh ε hεpos hε1
  rw [Centre.mem_ideal_iff _ (φ := φ') hφ'] at hmem
  have h1 := hmem b hb
  simp only at h1
  have h2 : exponentWeight wε b ≤ exponentWeight w b + ε * S := by
    unfold exponentWeight
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := hle k
    have h0 : (0 : ℝ) ≤ b k := Nat.cast_nonneg _
    nlinarith
  have h3 : ε * S ≤ δ := by
    have hεle : ε ≤ δ / (S + 1) := min_le_right _ _
    calc ε * S ≤ δ / (S + 1) * S := mul_le_mul_of_nonneg_right hεle hS0
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  linarith

end Limit

section Core

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleIndependence_prod_mem {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (C : Centre σ (ResidueField D)) {ι : Type*} (s : Finset ι) (y : ι → D) (n : ι → ℕ) (c : ι → ℝ)
    (hy : ∀ i ∈ s, y i ∈ rootIdeal hφ C (c i)) :
    ∏ i ∈ s, y i ^ n i ∈ rootIdeal hφ C (∑ i ∈ s, (n i : ℝ) * c i) := by
  classical
  have hpow : ∀ (z : D) (r : ℝ) (k : ℕ), z ∈ rootIdeal hφ C r → z ^ k ∈ rootIdeal hφ C (k * r) := by
    intro z r k hz
    induction k with
    | zero => simp [rootIdeal_of_nonpos hφ C (le_refl (0 : ℝ))]
    | succ k ih =>
      rw [pow_succ]
      have := rootIdeal_mul_le hφ C _ _ (Ideal.mul_mem_mul ih hz)
      convert this using 2; push_cast; ring
  induction s using Finset.induction_on with
  | empty => simp [rootIdeal_of_nonpos hφ C (le_refl (0 : ℝ))]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact rootIdeal_mul_le hφ C _ _ (Ideal.mul_mem_mul
      (hpow _ _ _ (hy a (Finset.mem_insert_self a s)))
      (ih fun i hi => hy i (Finset.mem_insert_of_mem hi)))

theorem admissibleIndependence_core (hD : IsClassDD D) (F : WeightedProjection D) {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ)
    {ι : Type*} {x : ι → D} {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι}
    (hf : IsCharacteristicSystem D φ x f) :
    ∃ (C : Centre σ (ResidueField D)) (e : Fin F.n ≃ σ) (c : ι → MvPowerSeries σ (ResidueField D)),
      (∀ s, C.w (e s) = F.w s) ∧ f.Admissible c C ∧
      ∀ a : ℝ, a ≤ 1 → F.ideal a ≤ rootIdeal hφ.isProjection C a := by
  classical
  obtain ⟨e, Y, hY, hY1, hY2⟩ := admissibleParameters_exists hD F hφ
  let C : Centre σ (ResidueField D) := ⟨Y, fun k => F.w (e.symm k), hY, fun k => F.w_nonneg _⟩
  have hCw : ∀ s, C.w (e s) = F.w s := fun s => by simp [C]

  have h1 : F.ideal 1 ≤ rootIdeal hφ.isProjection C 1 := by
    intro z hz
    obtain ⟨P, hPm, hP⟩ := rootIdeal_exists_charpoly hφ.isProjection z
    rw [rootIdeal_mem_iff_coeff hφ.isProjection C hPm hP 1]
    intro l hl
    refine admissibleIndependence_mem_of_forall hY _ _ fun ε hε hε1 => ?_
    refine ⟨fun k => admissibleThetaWeight F ε (e.symm k),
      fun k => (admissibleThetaWeight_pos F hε _).le, fun k => ?_, ?_⟩
    · show admissibleThetaWeight F ε (e.symm k) ≤ F.w (e.symm k) + ε
      unfold admissibleThetaWeight
      split_ifs with h
      · rw [h]; linarith
      · linarith
    · have hz' := admissibleTheta_le hD F hφ e hY hY1 hY2 hε hε1 hz
      rw [rootIdeal_mem_iff_coeff hφ.isProjection _ hPm hP 1] at hz'
      exact hz' l hl

  have ht : ∀ s, F.φ (MvPowerSeries.X s) ∈ rootIdeal hφ.isProjection C (F.w s) := by
    intro s
    by_cases h0 : F.w s = 0
    · rw [h0, rootIdeal_of_nonpos hφ.isProjection C le_rfl]; exact Submodule.mem_top
    by_cases hs : F.w s = 1
    · rw [hs]
      refine h1 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ?_))
      have := F.centre.Y_mem_ideal s
      simpa [WeightedProjection.centre, Centre.standard, hs] using this
    · have hsplit : F.φ (MvPowerSeries.X s) =
          φ (Y (e s)) - (φ (Y (e s)) - F.φ (MvPowerSeries.X s)) := by ring
      rw [hsplit]
      refine Ideal.sub_mem _ ?_ ?_
      · have hYm : C.Y (e s) ∈ C.ideal (F.w s) := by
          have := C.Y_mem_ideal (e s); rwa [hCw] at this
        exact rootIdeal_map_le hφ.isProjection C (F.w s) (Ideal.mem_map_of_mem φ hYm)
      · exact rootIdeal_antitone hφ.isProjection C (admissibleTangent_w_le_one F s)
          (h1 (hY2 s hs))
  have ha : ∀ a : ℝ, a ≤ 1 → F.ideal a ≤ rootIdeal hφ.isProjection C a := by
    intro a ha
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact rootIdeal_antitone hφ.isProjection C ha
        (h1 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
    · rw [Ideal.map_le_iff_le_comap, WeightedProjection.centre, Centre.ideal, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      simp only [Centre.standard] at hb ⊢
      rw [familyMonomial, map_prod]
      simp only [map_pow]
      exact rootIdeal_antitone hφ.isProjection C hb
        (admissibleIndependence_prod_mem hφ.isProjection C Finset.univ _ _ _ fun s _ => ht s)

  choose c hc using fun i => admissibleParameters_exists_sub_mem hD F hφ (x i)
  refine ⟨C, e, c, hCw, ?_, ha⟩
  rw [rootIdeal_admissible_iff hφ.isProjection hf c C]
  exact ⟨fun k => admissibleTangent_w_le_one F _, fun i => h1 (hc i)⟩

end Core

section Main

variable {σ κ : Type*} [Fintype σ] [Field κ]

def admissibleIndependenceReindex (C : Centre σ κ) (π : σ ≃ σ) : Centre σ κ :=
  ⟨fun s => C.Y (π s), fun s => C.w (π s),
    ⟨fun s => C.isParameters.mem_maximalIdeal (π s),
      C.isParameters.linearIndependent.comp π π.injective⟩,
    fun s => C.nonneg (π s)⟩

theorem admissibleIndependenceReindex_ideal (C : Centre σ κ) (π : σ ≃ σ) (a : ℝ) :
    (admissibleIndependenceReindex C π).ideal a = C.ideal a := by
  classical
  have hfm : ∀ b : σ →₀ ℕ, familyMonomial (admissibleIndependenceReindex C π).Y b =
      familyMonomial C.Y (Finsupp.equivMapDomain π b) := by
    intro b
    unfold familyMonomial
    simp only [admissibleIndependenceReindex, Finsupp.equivMapDomain_apply]
    exact Fintype.prod_equiv π _ _ (fun s => by simp)
  have hew : ∀ b : σ →₀ ℕ, exponentWeight (admissibleIndependenceReindex C π).w b =
      exponentWeight C.w (Finsupp.equivMapDomain π b) := by
    intro b
    unfold exponentWeight
    simp only [admissibleIndependenceReindex, Finsupp.equivMapDomain_apply]
    exact Fintype.sum_equiv π _ _ (fun s => by simp)
  have hinv : ∀ b : σ →₀ ℕ, Finsupp.equivMapDomain π (Finsupp.equivMapDomain π.symm b) = b := by
    intro b; ext t; simp [Finsupp.equivMapDomain_apply]
  unfold Centre.ideal
  congr 1
  ext g
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Finsupp.equivMapDomain π b, by rwa [← hew], (hfm b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨Finsupp.equivMapDomain π.symm b, ?_, ?_⟩
    · rw [hew, hinv]; exact hb
    · rw [hfm, hinv]

end Main

section Final

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleIndependence_main (hD : IsClassDD D) (F : WeightedProjection D) {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ)
    {ι : Type*} [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f) :
    ∃ (c : ι → MvPowerSeries σ (ResidueField D)) (C : Centre σ (ResidueField D)),
      f.Admissible c C ∧ (∃ e : Fin F.n ≃ σ, ∀ s, C.w (e s) = F.w s) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ (C.ideal a).map φ = F.ideal a := by
  classical
  obtain ⟨C2, e, c2, hw2, hadm2, hle2⟩ := admissibleIndependence_core hD F hφ hf
  obtain ⟨F', e', hw', hspan', hmap', -⟩ :=
    admissibleFacts_exists_weightedProjection hφ.isProjection hx hf hadm2
  have hF'ideal : ∀ a : ℝ, a ≤ 1 → F'.ideal a = rootIdeal hφ.isProjection C2 a := by
    intro a ha
    rw [rootIdeal_eq_sup hφ.isProjection hx hf hadm2 ha, WeightedProjection.ideal, hspan', hmap']
  have hFred : IsReductionProjection D F.φ :=
    admissibleFacts_isReductionProjection hD F.isProjection F.surjective_eval
      F.isCharacteristicSystem F.admissible
  obtain ⟨Cs, es, cs, hws, -, hles⟩ :=
    admissibleIndependence_core hD F' hFred F.isCharacteristicSystem
  obtain ⟨π, hπ⟩ : ∃ π : Fin F.n ≃ Fin F.n, π = e.trans (e'.trans es) := ⟨_, rfl⟩
  have hπw : ∀ s, Cs.w (π s) = F.w s := by
    intro s
    rw [hπ, Equiv.trans_apply, Equiv.trans_apply, hws, hw', hw2]
  have hρ : 0 < projectionRank D F.φ := F.isCharacteristicSystem.deg_eq ▸ F.system.deg_pos
  have hX : ∀ s, (MvPowerSeries.X s : MvPowerSeries (Fin F.n) (ResidueField D)) ∈
      (admissibleIndependenceReindex Cs π).ideal ((admissibleIndependenceReindex Cs π).w s) := by
    intro s
    have hCrw : (admissibleIndependenceReindex Cs π).w s = F.w s := hπw s
    rw [hCrw, admissibleIndependenceReindex_ideal]
    by_cases h0 : F.w s = 0
    · rw [h0, Cs.ideal_of_nonpos le_rfl]; exact Submodule.mem_top
    have hle1 : F.w s ≤ 1 := admissibleTangent_w_le_one F s
    have h1 : F.φ (MvPowerSeries.X s) ∈ F.ideal (F.w s) :=
      Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (F.centre.Y_mem_ideal s))
    have h2 := hle2 (F.w s) hle1 h1
    rw [← hF'ideal _ hle1] at h2
    have h3 := hles (F.w s) hle1 h2
    exact (rootIdeal_map_mem_iff F.isProjection hρ Cs _ _).1 h3
  have hequiv := Centre.equiv_of_mem_ideal (admissibleIndependenceReindex Cs π)
    F.centre.isParameters hX
  have hCs : ∀ a, Cs.ideal a = F.centre.ideal a := by
    intro a
    rw [← admissibleIndependenceReindex_ideal Cs π a, ← hequiv a]
    have hw : (admissibleIndependenceReindex Cs π).w = F.centre.w := funext hπw
    show Ideal.span {g | ∃ b, a ≤ exponentWeight (admissibleIndependenceReindex Cs π).w b ∧
        familyMonomial F.centre.Y b = g} =
      Ideal.span {g | ∃ b, a ≤ exponentWeight F.centre.w b ∧ familyMonomial F.centre.Y b = g}
    rw [hw]
  have hFideal : ∀ a : ℝ, a ≤ 1 → rootIdeal F.isProjection Cs a = F.ideal a := by
    intro a ha
    rw [rootIdeal_congr F.isProjection hCs a]
    refine (rootIdeal_eq_sup F.isProjection F.surjective_eval F.isCharacteristicSystem
      F.admissible ha).trans ?_
    simp [WeightedProjection.ideal, WeightedProjection.centre]
  refine ⟨c2, C2, hadm2, ⟨e, hw2⟩, fun a _ ha1 => ?_⟩
  rw [← rootIdeal_eq_sup hφ.isProjection hx hf hadm2 ha1]
  refine le_antisymm ?_ (hle2 a ha1)
  rw [← hF'ideal a ha1, ← hFideal a ha1]
  exact hles a ha1

end Final

end LocalInvariant

end LargeCharacteristic

end
