import LargeCharacteristic.Descent.LiftClassDD
import LargeCharacteristic.Descent.LiftPerturb
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.MonicSystemAnyField
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

namespace LargeCharacteristic.CharZero

open IsLocalRing LargeCharacteristic.Descent

section Exists

variable {D : Type*} [CommRing D] [IsLocalRing D] [CharZero (ResidueField D)] {N : ℕ} [NeZero N]

theorem classDDLift_exists (hD : IsClassDD D) (g : Gauge N) (hg : GoodLarge g)
    (hdim : ringKrullDim D < N) :
    ∃ (m e f : ℕ) (x : Fin m → D) (Y : Fin e → D) (u : Fin f → D) (w : Fin e → ℚ),
      IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x Y u w := by
  classical
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := CharZero.ClassDD.exists_optimal hD g hg hdim
  have := hD.isNoetherianRing
  obtain ⟨z, hz⟩ : ∃ z : Fin m → D, z = fun i => x i - φ (c i) := ⟨_, rfl⟩
  have hzi : ∀ i, z i = x i - φ (c i) := fun i => by rw [hz]
  have hρ : 0 < projectionRank D φ := hf.deg_eq ▸ f.deg_pos
  have hadm := (LocalInvariant.rootIdeal_admissible_iff hφ.isProjection hf c C).1 hJ.1
  have hadmz : ∀ i, z i ∈ LocalInvariant.rootIdeal hφ.isProjection C 1 := fun i =>
    (hzi i) ▸ hadm.2 i
  have hcard : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD hφ.isProjection hdim).le
  choose wq hwq using CharZero.MonicSystem.IsOptimal.weights_rational f g hg hcard hJ
  have hmu : ClassDD.mu D = f.deg := by rw [hf.deg_eq, ClassDD.projectionRank_eq_mu hD hφ]
  have hd : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ClassDD.dIdeal D g a = Ideal.span (Set.range z) ⊔ (C.ideal a).map φ := fun a ha ha1 => by
    rw [CharZero.ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ ha ha1, ← hz]
  have hzm : ∀ i, z i ∈ maximalIdeal D := by
    intro i
    have h1 : z i ∈ ClassDD.dIdeal D g 1 := by
      rw [hd 1 one_pos le_rfl]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    exact le_maximalIdeal (CharZero.ClassDD.dIdeal_isPrimary hD g hg hdim one_pos le_rfl).1.ne_top h1
  have hYm : ∀ s, φ (C.Y s) ∈ maximalIdeal D := fun s =>
    liftClassDD_map_mem_maximalIdeal hφ.isProjection (C.isParameters.mem_maximalIdeal s)
  have hVm : ∀ s, C.Y s ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) := fun s => by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      mem_seriesMaximalIdeal.1 (C.isParameters.mem_maximalIdeal s)]
    exact not_isUnit_zero
  have hzle : Ideal.span (Set.range z) ≤ maximalIdeal D :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hzm i)
  have hmax : maximalIdeal D ≤ Ideal.span (Set.range z ∪ Set.range fun s => φ (C.Y s)) := by
    intro d hdm
    obtain ⟨h, hh⟩ := LocalInvariant.rootIdeal_exists_sub_mem hx c d
    rw [← hz] at hh
    have hφh : φ h ∈ maximalIdeal D := by
      have : φ h = d - (d - φ h) := by ring
      rw [this]
      exact Ideal.sub_mem _ hdm (hzle hh)
    have hhm : h ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hφh ⊢
      exact fun hu => hφh (hu.map φ)
    have h2 := Ideal.mem_map_of_mem φ (liftClassDD_maximalIdeal_le_span C hhm)
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have : d = (d - φ h) + φ h := by ring
    rw [this, Ideal.span_union]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hh) (Ideal.mem_sup_right h2)
  have hT : Set.range z ∪ Set.range (fun s => φ (C.Y s)) ⊆ maximalIdeal D := by
    rintro _ (⟨i, rfl⟩ | ⟨s, rfl⟩)
    exacts [hzm i, hYm s]
  have hTimg : cotClass '' (Set.range z ∪ Set.range fun s => φ (C.Y s)) =
      Set.range (fun s => cotClass (φ (C.Y s))) ∪ Set.range (fun i => cotClass (z i)) := by
    ext v
    simp only [Set.image_union, Set.mem_union, Set.mem_image, Set.mem_range]
    constructor
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
      exacts [Or.inr ⟨i, rfl⟩, Or.inl ⟨s, rfl⟩]
    · rintro (⟨s, rfl⟩ | ⟨i, rfl⟩)
      exacts [Or.inr ⟨_, ⟨s, rfl⟩, rfl⟩, Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩]
  have hspanW : Submodule.span (ResidueField D)
      (Set.range (fun s => cotClass (φ (C.Y s))) ∪ Set.range (fun i => cotClass (z i))) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨⟨d, hdm⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal D) v
    rw [← cotClass_of_mem hdm, ← hTimg]
    exact (cotClass_mem_span_iff hT hdm).2 (Ideal.mem_sup_left (hmax hdm))
  obtain ⟨S, hliS, hspanS⟩ := liftClassDD_exists_completion _ _
    (liftClassDD_linearIndependent hD hφ C) hspanW
  obtain ⟨eP⟩ : Nonempty (Fin (Fintype.card {s // 0 < C.w s}) ≃ {s // 0 < C.w s}) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨eU⟩ : Nonempty (Fin (Fintype.card {s // ¬ 0 < C.w s}) ≃ {s // ¬ 0 < C.w s}) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨eS⟩ : Nonempty (Fin S.card ≃ S) := ⟨S.equivFin.symm⟩
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin S.card → D, xs = fun k => z (eS k) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (Fintype.card {s // 0 < C.w s}) → D,
    Y = fun j => φ (C.Y (eP j)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin (Fintype.card {s // ¬ 0 < C.w s}) → D,
    u = fun j => φ (C.Y (eU j)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin (Fintype.card {s // 0 < C.w s}) → ℚ, ∀ j, (w j : ℝ) = C.w (eP j) :=
    ⟨fun j => wq (eP j), fun j => (hwq _).symm⟩
  have hI : ∀ a : ℝ, (C.ideal a).map φ = weightedMonomialIdeal Y (fun j => (w j : ℝ)) a := by
    intro a
    rw [show (fun j => (w j : ℝ)) = fun j => C.w (eP j) from funext hw, hY]
    exact liftClassDD_map_ideal C φ eP a
  have hYU : Set.range Y ∪ Set.range u = Set.range fun s => φ (C.Y s) := by
    ext d
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, by rw [hY]⟩
      · exact ⟨_, by rw [hu]⟩
    · rintro ⟨s, rfl⟩
      by_cases hs : 0 < C.w s
      · exact Or.inl ⟨eP.symm ⟨s, hs⟩, by simp [hY]⟩
      · exact Or.inr ⟨eU.symm ⟨s, hs⟩, by simp [hu]⟩
  have hxsz : Set.range xs ⊆ Set.range z := by
    rintro _ ⟨k, rfl⟩
    exact ⟨eS k, by rw [hxs]⟩
  have hspanm : Ideal.span (Set.range xs ∪ Set.range Y ∪ Set.range u) = maximalIdeal D := by
    refine span_eq_maximalIdeal_of_cotClass ?_ ?_
    · rw [Set.union_assoc, hYU]
      rintro _ (⟨k, rfl⟩ | ⟨s, rfl⟩)
      · exact hT (Or.inl (hxsz ⟨k, rfl⟩))
      · exact hYm s
    · rw [eq_top_iff, ← hspanS, Submodule.span_le]
      rintro _ ⟨v | ⟨i, hi⟩, rfl⟩
      · refine Submodule.subset_span ⟨φ (C.Y v), ?_, rfl⟩
        rw [Set.union_assoc, hYU]
        exact Or.inr ⟨v, rfl⟩
      · refine Submodule.subset_span ⟨z i, Or.inl (Or.inl ⟨eS.symm ⟨i, hi⟩, by simp [hxs]⟩), rfl⟩
  have hdec : ∀ i, z i ∈ Ideal.span (Set.range xs) ⊔ (C.ideal 1).map φ := by
    have hmJ : maximalIdeal D ≤ Ideal.span (Set.range xs) ⊔
        (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map φ := by
      rw [← hspanm, Set.union_assoc, hYU, Ideal.span_union]
      refine sup_le_sup_left ?_ _
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact Ideal.mem_map_of_mem φ (hVm s)
    have hxsR : Ideal.span (Set.range xs) ≤ LocalInvariant.rootIdeal hφ.isProjection C 1 := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := hxsz ⟨k, rfl⟩
      rw [← hi]
      exact hadmz i
    intro i
    obtain ⟨v, hv⟩ := liftClassDD_exists_sub_mem hφ.isProjection _ hmJ (z i)
    have hφv : φ v ∈ LocalInvariant.rootIdeal hφ.isProjection C 1 := by
      have : φ v = z i - (z i - φ v) := by ring
      rw [this]
      exact Ideal.sub_mem _ (hadmz i) (hxsR hv)
    have hv1 := (LocalInvariant.rootIdeal_map_mem_iff hφ.isProjection hρ C v 1).1 hφv
    have : z i = (z i - φ v) + φ v := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hv)
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem φ hv1))
  have hef : Fintype.card {s // 0 < C.w s} + Fintype.card {s // ¬ 0 < C.w s} = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_fin]
  refine ⟨S.card, _, _, xs, Y, u, w, ⟨?_, hspanm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have h2 : (0 : ℝ) < (w j : ℝ) := (hw j).symm ▸ (eP j).2
    have h3 : (w j : ℝ) ≤ 1 := (hw j).symm ▸ hadm.1 _
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  · have hfr := finrank_span_eq_card hliS
    rw [hspanS, finrank_top, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hfr
    rw [hfr, add_assoc, hef, add_comm]
  · rw [hef]
    exact liftClassDD_ringKrullDim hD hφ.isProjection
  · intro a ha ha1
    rw [hd a ha ha1, hI a]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (Ideal.span_mono hxsz) _)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 := hdec i
    rw [hI 1] at h1
    have hle : weightedMonomialIdeal Y (fun j => (w j : ℝ)) 1 ≤
        weightedMonomialIdeal Y (fun j => (w j : ℝ)) a := by
      rw [← hI, ← hI]
      exact Ideal.map_mono (C.ideal_antitone ha1)
    exact (sup_le_sup_left hle (Ideal.span (Set.range xs))) h1
  · rw [CharZero.ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ, ← hz]
    have hplus : C.plusIdeal.map φ = Ideal.span (Set.range Y) := by
      rw [Centre.plusIdeal, Ideal.map_span, hY]
      congr 1
      ext d
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨eP.symm ⟨s, hs⟩, by simp⟩
      · rintro ⟨j, rfl⟩
        exact ⟨C.Y (eP j), ⟨eP j, (eP j).2, rfl⟩, rfl⟩
    rw [hplus, Ideal.span_union]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (Ideal.span_mono hxsz) _)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hle : (C.ideal 1).map φ ≤ Ideal.span (Set.range Y) := by
      rw [hI]
      exact liftClassDD_weightedMonomialIdeal_le_span Y _ one_pos
    exact (sup_le_sup_left hle (Ideal.span (Set.range xs))) (hdec i)
  · intro k
    rw [hmu]
    refine ⟨fun l => φ ((Polynomial.taylor (c (eS k)) (f.f (eS k))).coeff (f.deg - l)), ?_, ?_⟩
    · intro l hl1 hl
      rw [← hI]
      exact Ideal.mem_map_of_mem φ (hJ.1.2 _ l hl1 hl)
    · have hmon : (Polynomial.taylor (c (eS k)) (f.f (eS k))).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_taylor]
        exact f.monic _
      have hdeg : (Polynomial.taylor (c (eS k)) (f.f (eS k))).natDegree = f.deg := by
        rw [Polynomial.natDegree_taylor, f.natDegree_eq]
      have h0 : (Polynomial.taylor (c (eS k)) (f.f (eS k))).eval₂ φ (z (eS k)) = 0 := by
        rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, Polynomial.eval₂_add,
          Polynomial.eval₂_X, Polynomial.eval₂_C, hzi, sub_add_cancel]
        exact LocalInvariant.improvement_eval₂_eq_zero hD hφ.isProjection (hf.map_eq _)
      have h5 := liftClassDD_monic_eq φ _ hmon _ h0
      rw [hdeg] at h5
      rw [hxs]
      exact h5

end Exists

section Perturb

open MvPowerSeries LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D] [CharZero (ResidueField D)]

theorem classDDLift_monic (hD : IsClassDD D) {m e f : ℕ} (x₀ x : Fin m → D)
    (Y₀ Y : Fin e → D) (u₀ u : Fin f → D) (W : Fin e → ℝ) (hWpos : ∀ j, 0 < W j)
    (hWle : ∀ j, W j ≤ 1)
    (hspan₀ : Ideal.span (Set.range x₀ ∪ Set.range Y₀ ∪ Set.range u₀) = maximalIdeal D)
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal D)
    (hdimL : ringKrullDim D = ((e + f : ℕ) : WithBot ℕ∞))
    (hmon₀ : ∀ i, ∃ c : ℕ → D, (∀ l, 1 ≤ l → l ≤ ClassDD.mu D →
      c l ∈ weightedMonomialIdeal Y₀ W l) ∧
      x₀ i ^ ClassDD.mu D + ∑ l ∈ Finset.Icc 1 (ClassDD.mu D), c l * x₀ i ^ (ClassDD.mu D - l) = 0)
    (hxF : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W 1)
    (hYF : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W (W j))
    (hu : ∀ k, u k - u₀ k ∈ maximalIdeal D ^ 2) :
    ∀ i, ∃ c : ℕ → D, (∀ l, 1 ≤ l → l ≤ ClassDD.mu D → c l ∈ weightedMonomialIdeal Y W l) ∧
      x i ^ ClassDD.mu D + ∑ l ∈ Finset.Icc 1 (ClassDD.mu D), c l * x i ^ (ClassDD.mu D - l) = 0 := by
  have : IsNoetherianRing D := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  obtain ⟨ι, hι⟩ := LargeCharacteristic.CharZero.exists_coefficientField (D := D)
  have hW0 : ∀ j, 0 ≤ W j := fun j => (hWpos j).le
  have hFm : ∀ a : ℝ, 0 < a → liftPerturb_fil x₀ Y₀ W a ≤ maximalIdeal D := fun a ha =>
    (liftPerturb_fil_le_span x₀ Y₀ W ha).trans (by
      rw [← hspan₀]; exact Ideal.span_mono Set.subset_union_left)
  have hsp₀ : Ideal.span (Set.range x₀ ∪ Set.range (Fin.append Y₀ u₀)) = maximalIdeal D := by
    rw [liftPerturb_range_append, ← Set.union_assoc]; exact hspan₀
  have hYt₀ : Ideal.span (Set.range Y₀) ≤ Ideal.span (Set.range (Fin.append Y₀ u₀)) := by
    rw [liftPerturb_range_append]; exact Ideal.span_mono Set.subset_union_left
  have hnil₀ : ∀ i, ∃ r : ℕ, x₀ i ^ r ∈ Ideal.span (Set.range (Fin.append Y₀ u₀)) := by
    intro i
    obtain ⟨c, hc, heq⟩ := hmon₀ i
    refine ⟨ClassDD.mu D, ?_⟩
    rw [eq_neg_of_add_eq_zero_left heq]
    refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
    exact Ideal.mul_mem_right _ _ (hYt₀ (liftPerturb_wmi_le_span Y₀ W hl0 (hc l hl1 hlμ)))
  obtain ⟨Φ₀, -, hΦ₀X, hΦ₀, hsurj₀⟩ :=
    liftProjection_exists_projection ι hι hdimL (Fin.append Y₀ u₀) x₀ hsp₀ hnil₀
  obtain ⟨fs₀, hfs₀⟩ := exists_isCharacteristicSystem hΦ₀ x₀
  have hwt1 : ∀ η : ℝ, η ≤ 1 → ∀ s, liftPerturb_wt (f := f) W η s ≤ 1 := by
    intro η hη s
    induction s using Fin.addCases with
    | left j => rw [liftPerturb_wt_left]; exact hWle j
    | right k => rw [liftPerturb_wt_right]; exact hη
  have hadm₀ := liftProjection_admissible_of_monic hΦ₀ x₀ hfs₀
    (Centre.standard (liftPerturb_wt W 0) (liftPerturb_wt_nonneg hW0 le_rfl))
    (hwt1 0 zero_le_one) (ClassDD.mu D) (fun i => by
      obtain ⟨c, hc, heq⟩ := hmon₀ i
      refine ⟨c, fun l hl1 hlμ => ?_, heq⟩
      rw [liftPerturb_map_ideal Φ₀ Y₀ u₀ hΦ₀X W hW0]
      exact hc l hl1 hlμ)
  obtain ⟨N, hN⟩ :=
    (isReductionProjection_of_admissible hD hΦ₀ hsurj₀ hfs₀ hadm₀).exists_reduction
  have hpI : ∀ (Φ : MvPowerSeries (Fin (e + f)) (ResidueField D) →+* D) (t : Fin (e + f) → D),
      (∀ s, Φ (X s) = t s) → projectionIdeal D Φ = Ideal.span (Set.range t) := by
    intro Φ t h
    unfold projectionIdeal
    rw [show (fun s => Φ (X s)) = t from funext h]
  rw [hpI Φ₀ _ hΦ₀X] at hN
  have hT₀ : Ideal.span (Set.range (Fin.append Y₀ u₀)) ≤
      Ideal.span (Set.range (Fin.append Y u)) ⊔ maximalIdeal D ^ 2 := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    refine SetLike.mem_coe.2 ?_
    induction s using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      have hd : Y j - Y₀ j ∈ maximalIdeal D ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mono_right (hFm _ (hWpos j)) (hYF j)
      have e1 : Y₀ j = Y j - (Y j - Y₀ j) := by ring
      rw [e1]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
        ⟨Fin.castAdd f j, Fin.append_left Y u j⟩)) (Ideal.mem_sup_right hd)
    | right k =>
      rw [Fin.append_right]
      have e1 : u₀ k = u k - (u k - u₀ k) := by ring
      rw [e1]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span
        ⟨Fin.natAdd e k, Fin.append_right Y u k⟩)) (Ideal.mem_sup_right (hu k))
  have hNT : maximalIdeal D ^ (N + 1) ≤
      Ideal.span (Set.range (Fin.append Y u)) * maximalIdeal D ^ N := by
    refine liftPerturb_nakayama ?_
    calc maximalIdeal D ^ (N + 1)
        = Ideal.span (Set.range (Fin.append Y₀ u₀)) * maximalIdeal D ^ N := hN
      _ ≤ (Ideal.span (Set.range (Fin.append Y u)) ⊔ maximalIdeal D ^ 2) * maximalIdeal D ^ N :=
          Ideal.mul_mono_left hT₀
      _ = Ideal.span (Set.range (Fin.append Y u)) * maximalIdeal D ^ N ⊔
            maximalIdeal D * maximalIdeal D ^ (N + 1) := by
          rw [Ideal.sup_mul]
          congr 1
          ring
  have hsp : Ideal.span (Set.range x ∪ Set.range (Fin.append Y u)) = maximalIdeal D := by
    rw [liftPerturb_range_append, ← Set.union_assoc]; exact hspan
  have hTm : Ideal.span (Set.range (Fin.append Y u)) ≤ maximalIdeal D := by
    rw [← hsp]; exact Ideal.span_mono Set.subset_union_right
  have hxm : ∀ i, x i ∈ maximalIdeal D := fun i => by
    rw [← hsp]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hnil : ∀ i, ∃ r : ℕ, x i ^ r ∈ Ideal.span (Set.range (Fin.append Y u)) := fun i =>
    ⟨N + 1, Ideal.mul_le_left (hNT (Ideal.pow_mem_pow (hxm i) _))⟩
  obtain ⟨Φ, -, hΦX, hΦ, hsurj⟩ :=
    liftProjection_exists_projection ι hι hdimL (Fin.append Y u) x hsp hnil
  have hred : IsReductionProjection D Φ := ⟨hΦ, N, by
    rw [hpI Φ _ hΦX]
    refine le_antisymm hNT ?_
    rw [pow_succ']
    exact Ideal.mul_mono_left hTm⟩
  obtain ⟨fs, hfs⟩ := exists_isCharacteristicSystem hΦ x
  have hdeg : fs.deg = ClassDD.mu D := hfs.deg_eq.trans (ClassDD.projectionRank_eq_mu hD hred)
  have hboot : ∀ η : ℝ, ∀ hη : 0 < η, η ≤ 1 → ∀ i, x i ∈ rootIdeal hΦ
      (Centre.standard (k := ResidueField D) (liftPerturb_wt W η)
        (liftPerturb_wt_nonneg hW0 hη.le)) 1 := by
    intro η hη hη1
    set C := Centre.standard (k := ResidueField D) (liftPerturb_wt (f := f) W η)
      (liftPerturb_wt_nonneg hW0 hη.le) with hC
    have hXR : ∀ s, Fin.append Y u s ∈ rootIdeal hΦ C (liftPerturb_wt W η s) := fun s => by
      rw [← hΦX s]
      exact rootIdeal_map_le hΦ C _ (Ideal.mem_map_of_mem Φ (Centre.standard_X_mem_ideal _ _ s))
    have hYR : ∀ j, Y j ∈ rootIdeal hΦ C (W j) := fun j => by
      have h1 := hXR (Fin.castAdd f j)
      rwa [Fin.append_left, liftPerturb_wt_left] at h1
    have huR : ∀ k, u k ∈ rootIdeal hΦ C η := fun k => by
      have h1 := hXR (Fin.natAdd e k)
      rwa [Fin.append_right, liftPerturb_wt_right] at h1
    have hP0 : 0 ≤ ∏ j, W j := Finset.prod_nonneg fun j _ => hW0 j
    have hP1 : ∏ j, W j ≤ 1 := Finset.prod_le_one₀ (fun j _ => hW0 j) fun j _ => hWle j
    have hκ₀ : 0 < η * ∏ j, W j := mul_pos hη (Finset.prod_pos fun j _ => hWpos j)
    have hκη : η * ∏ j, W j ≤ η := mul_le_of_le_one_right hη.le hP1
    have hκW : ∀ j, η * ∏ k, W k ≤ W j := fun j => by
      have h1 : ∏ k, W k ≤ W j := by
        rw [← Finset.mul_prod_erase Finset.univ W (Finset.mem_univ j)]
        exact mul_le_of_le_one_right (hW0 j)
          (Finset.prod_le_one₀ (fun k _ => hW0 k) fun k _ => hWle k)
      calc η * ∏ k, W k ≤ 1 * ∏ k, W k := mul_le_mul_of_nonneg_right hη1 hP0
        _ ≤ W j := by rw [one_mul]; exact h1
    have hTR : Ideal.span (Set.range (Fin.append Y u)) ≤ rootIdeal hΦ C (η * ∏ j, W j) := by
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      refine SetLike.mem_coe.2 ?_
      induction s using Fin.addCases with
      | left j => rw [Fin.append_left]; exact rootIdeal_antitone hΦ C (hκW j) (hYR j)
      | right k => rw [Fin.append_right]; exact rootIdeal_antitone hΦ C hκη (huR k)
    have hmR : maximalIdeal D ≤ rootIdeal hΦ C ((η * ∏ j, W j) / ((N + 1 : ℕ) : ℝ)) :=
      fun d hd => liftPerturb_rootIdeal_of_pow hΦ C (Nat.succ_pos N)
        (hTR (Ideal.mul_le_left (hNT (Ideal.pow_mem_pow hd _))))
    exact liftPerturb_bootstrap (rootIdeal hΦ C) (rootIdeal_antitone hΦ C) (rootIdeal_mul_le hΦ C)
      (rootIdeal_of_nonpos hΦ C le_rfl) (ClassDD.mu D)
      (fun ρ _ d c hc heq => liftPerturb_rootIdeal_newton hΦ C (ClassDD.mu D) ρ d c hc heq)
      (div_pos hκ₀ (by positivity)) hmR x₀ x Y₀ Y W hWpos hWle hYR hmon₀ hxF hYF
  intro i
  have hPdeg : (fs.f i).natDegree = ClassDD.mu D := (fs.natDegree_eq i).trans hdeg
  have hcoef : ∀ l, l ≤ ClassDD.mu D → (fs.f i).coeff (ClassDD.mu D - l) ∈
      (Centre.standard (k := ResidueField D) (liftPerturb_wt (f := f) W 0)
        (liftPerturb_wt_nonneg hW0 le_rfl)).ideal l := by
    intro l hl
    refine liftPerturb_limit W hW0 l _ fun η hη hη1 => ?_
    have h1 := (rootIdeal_mem_iff_coeff hΦ _ (fs.monic i) (hfs.map_eq i) 1).1 (hboot η hη hη1 i)
    have h2 := h1 l (by rw [hPdeg]; exact hl)
    rwa [mul_one, hPdeg] at h2
  have hCH : (fs.f i).eval₂ Φ (x i) = 0 :=
    admissibleParameters_eval₂_charpoly hD hΦ (x i) (hfs.map_eq i)
  refine ⟨fun l => Φ ((fs.f i).coeff (ClassDD.mu D - l)), fun l hl1 hlμ => ?_, ?_⟩
  · rw [← liftPerturb_map_ideal Φ Y u hΦX W hW0]
    exact Ideal.mem_map_of_mem Φ (hcoef l hlμ)
  · rw [Polynomial.eval₂_eq_sum_range, hPdeg, Finset.sum_range_succ] at hCH
    have hlead : (fs.f i).coeff (ClassDD.mu D) = 1 := by
      rw [← hPdeg]; exact (fs.monic i).coeff_natDegree
    rw [hlead, map_one, one_mul] at hCH
    have hsum : ∑ l ∈ Finset.Icc 1 (ClassDD.mu D),
        Φ ((fs.f i).coeff (ClassDD.mu D - l)) * x i ^ (ClassDD.mu D - l) =
          ∑ k ∈ Finset.range (ClassDD.mu D), Φ ((fs.f i).coeff k) * x i ^ k := by
      refine Finset.sum_nbij' (fun l => ClassDD.mu D - l) (fun k => ClassDD.mu D - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro l hl
        simp only [Finset.mem_Icc] at hl ⊢
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro l _
        rfl
    show x i ^ ClassDD.mu D + ∑ l ∈ Finset.Icc 1 (ClassDD.mu D),
        Φ ((fs.f i).coeff (ClassDD.mu D - l)) * x i ^ (ClassDD.mu D - l) = 0
    rw [hsum, add_comm]
    exact hCH

end Perturb

section Lift

variable {D : Type*} [CommRing D] [IsLocalRing D] {N : ℕ}

private theorem classDDLift_mem_of_sub {I : Ideal D} {a b : D} (h : a - b ∈ I) (hb : b ∈ I) :
    a ∈ I := by
  have : a = (a - b) + b := by ring
  rw [this]
  exact I.add_mem h hb

private theorem classDDLift_mem_sup_of_sub {I J : Ideal D} {a b : D} (h : b - a ∈ J) (hb : b ∈ I) :
    a ∈ I ⊔ J := by
  have : a = b - (b - a) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left hb) (Ideal.mem_sup_right h)

private theorem classDDLift_core [IsNoetherianRing D] (g : Gauge N) {m e f : ℕ}
    (x₀ x : Fin m → D) (Y₀ Y : Fin e → D) (u₀ u : Fin f → D) (W : Fin e → ℝ)
    (hWpos : ∀ j, 0 < W j) (hWle : ∀ j, W j ≤ 1)
    (hspan : Ideal.span (Set.range x₀ ∪ Set.range Y₀ ∪ Set.range u₀) = maximalIdeal D)
    (hdF : ∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D g a = liftPerturb_fil x₀ Y₀ W a)
    (hx : ∀ i, x i - x₀ i ∈ maximalIdeal D * ClassDD.dIdeal D g 1)
    (hY : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * ClassDD.dIdeal D g (W j))
    (hu : ∀ i, u i - u₀ i ∈ maximalIdeal D ^ 2) :
    Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal D ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 →
        liftPerturb_fil x₀ Y₀ W a = Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y W a) ∧
      Ideal.span (Set.range x₀ ∪ Set.range Y₀) = Ideal.span (Set.range x ∪ Set.range Y) := by
  have hF : ∀ a b, liftPerturb_fil x₀ Y₀ W a * liftPerturb_fil x₀ Y₀ W b ≤
      liftPerturb_fil x₀ Y₀ W (a + b) := liftPerturb_fil_mul x₀ Y₀ W
  have hF0 : liftPerturb_fil x₀ Y₀ W 0 = ⊤ := liftPerturb_fil_of_nonpos x₀ Y₀ W le_rfl
  have hFP : ∀ a : ℝ, 0 < a → liftPerturb_fil x₀ Y₀ W a ≤ Ideal.span (Set.range x₀ ∪ Set.range Y₀) :=
    fun a ha => liftPerturb_fil_le_span x₀ Y₀ W ha
  have hPM : Ideal.span (Set.range x₀ ∪ Set.range Y₀) ≤ maximalIdeal D := by
    rw [← hspan]
    exact Ideal.span_mono Set.subset_union_left
  have hx' : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W 1 := fun i => by
    rw [← hdF 1 one_pos le_rfl]; exact hx i
  have hY' : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ W (W j) := fun j => by
    rw [← hdF (W j) (hWpos j) (hWle j)]; exact hY j
  have hclose : ∀ j, liftPerturb_close (liftPerturb_fil x₀ Y₀ W) (maximalIdeal D) (W j) (Y j)
      (Y₀ j) := fun j =>
    ⟨classDDLift_mem_of_sub (Ideal.mul_le_right (hY' j)) (liftPerturb_Y_mem_fil x₀ Y₀ W j),
      liftPerturb_Y_mem_fil x₀ Y₀ W j, hY' j⟩
  have hxF : ∀ i a, a ≤ 1 → x i ∈ liftPerturb_fil x₀ Y₀ W a := fun i a ha =>
    liftPerturb_fil_antitone x₀ Y₀ W ha
      (classDDLift_mem_of_sub (Ideal.mul_le_right (hx' i)) (liftPerturb_x_mem_fil x₀ Y₀ W i 1))
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm ?_ (liftPerturb_nakayama ?_)
    · rw [Ideal.span_le]
      rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · exact classDDLift_mem_of_sub (Ideal.mul_le_left (hx' i))
          (hPM (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
      · exact classDDLift_mem_of_sub (Ideal.mul_le_left (hY' j))
          (hPM (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
      · refine classDDLift_mem_of_sub (Ideal.pow_le_self two_ne_zero (hu k)) ?_
        rw [← hspan]
        exact Ideal.subset_span (Or.inr ⟨k, rfl⟩)
    · conv_lhs => rw [← hspan]
      rw [Ideal.span_le]
      rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩)
      · exact classDDLift_mem_sup_of_sub (Ideal.mul_mono_right ((hFP 1 one_pos).trans hPM) (hx' i))
          (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
      · exact classDDLift_mem_sup_of_sub
          (Ideal.mul_mono_right ((hFP (W j) (hWpos j)).trans hPM) (hY' j))
          (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
      · exact classDDLift_mem_sup_of_sub (by rw [← pow_two]; exact hu k)
          (Ideal.subset_span (Or.inr ⟨k, rfl⟩))
  · intro a ha ha1
    refine le_antisymm (liftPerturb_nakayama ?_) ?_
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact classDDLift_mem_sup_of_sub
          (Ideal.mul_mono_right (liftPerturb_fil_antitone x₀ Y₀ W ha1) (hx' i))
          (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      · rw [weightedMonomialIdeal, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        have hc := liftPerturb_close_prod hF hF0 hclose b
        exact classDDLift_mem_sup_of_sub
          (Ideal.mul_mono_right (liftPerturb_fil_antitone x₀ Y₀ W hb) hc.2.2)
          (Ideal.mem_sup_right (Ideal.subset_span ⟨b, hb, rfl⟩))
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hxF i a ha1
      · rw [weightedMonomialIdeal, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        exact liftPerturb_fil_antitone x₀ Y₀ W hb (liftPerturb_close_prod hF hF0 hclose b).1
  · refine le_antisymm (liftPerturb_nakayama ?_) ?_
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact classDDLift_mem_sup_of_sub (Ideal.mul_mono_right (hFP 1 one_pos) (hx' i))
          (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
      · exact classDDLift_mem_sup_of_sub (Ideal.mul_mono_right (hFP (W j) (hWpos j)) (hY' j))
          (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hFP 1 one_pos (hxF i 1 le_rfl)
      · exact hFP (W j) (hWpos j) (hclose j).1

theorem classDDLift_of_sub_mem [CharZero (ResidueField D)] (hD : IsClassDD D) (g : Gauge N) {m e f : ℕ}
    (x₀ x : Fin m → D) (Y₀ Y : Fin e → D) (u₀ u : Fin f → D) (w : Fin e → ℚ)
    (hL : IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x₀ Y₀ u₀ w)
    (hx : ∀ i, x i - x₀ i ∈ maximalIdeal D * ClassDD.dIdeal D g 1)
    (hY : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * ClassDD.dIdeal D g (w j))
    (hu : ∀ i, u i - u₀ i ∈ maximalIdeal D ^ 2) :
    IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x Y u w := by
  have : IsNoetherianRing D := hD.isNoetherianRing
  obtain ⟨hw, hspan, hrank, hdimL, hideal, hcentre, hmon₀⟩ := hL
  have hWpos : ∀ j, (0 : ℝ) < (w j : ℝ) := fun j => by exact_mod_cast (hw j).1
  have hWle : ∀ j, (w j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hw j).2
  obtain ⟨h1, h2, h3⟩ := classDDLift_core g x₀ x Y₀ Y u₀ u (fun j => (w j : ℝ)) hWpos hWle
    hspan hideal hx hY hu
  have hxF : ∀ i, x i - x₀ i ∈ maximalIdeal D * liftPerturb_fil x₀ Y₀ (fun j => (w j : ℝ)) 1 :=
    fun i => by have h := hx i; rw [hideal 1 one_pos le_rfl] at h; exact h
  have hYF : ∀ j, Y j - Y₀ j ∈
      maximalIdeal D * liftPerturb_fil x₀ Y₀ (fun j => (w j : ℝ)) (w j : ℝ) :=
    fun j => by have h := hY j; rw [hideal (w j) (hWpos j) (hWle j)] at h; exact h
  refine ⟨hw, h1, hrank, hdimL, fun a ha ha1 => (hideal a ha ha1).trans (h2 a ha ha1),
    hcentre.trans h3, ?_⟩
  exact classDDLift_monic hD x₀ x Y₀ Y u₀ u (fun j => (w j : ℝ)) hWpos hWle hspan h1
    hdimL hmon₀ hxF hYF hu

end Lift

end LargeCharacteristic.CharZero

end
