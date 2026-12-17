import Desingularization.WeakFactorization.Fans.StarSubdivisionSupport
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {d : ℕ}

theorem linearIndependent_of_coeff_eq_zero {s : Finset (Fin d → ℤ)}
    (h : ∀ e : (Fin d → ℤ) → ℚ, ∑ w ∈ s, e w • toRatVec w = 0 → ∀ w ∈ s, e w = 0) :
    LinearIndependent ℚ (fun w : (s : Set (Fin d → ℤ)) => toRatVec (w : Fin d → ℤ)) := by
  exact (linearIndepOn_finset_iff (v := toRatVec (d := d))).mpr h

noncomputable def starCoefficientMin (τ : Finset (Fin d → ℤ)) (hne : τ.Nonempty) (c a : (Fin d → ℤ) → ℚ) : ℚ :=
  τ.inf' hne (fun u => a u / c u)

noncomputable def starResidualCoefficients (τ : Finset (Fin d → ℤ)) (hne : τ.Nonempty) (c a : (Fin d → ℤ) → ℚ) :
    (Fin d → ℤ) → ℚ := fun w => a w - starCoefficientMin τ hne c a * c w

section
variable {τ κ : Finset (Fin d → ℤ)} {hne : τ.Nonempty} {v : Fin d → ℤ} {c a : (Fin d → ℤ) → ℚ}
  {x : Fin d → ℚ}

theorem starCoefficientMin_nonneg (ha : ∀ w, 0 ≤ a w) (hpos : ∀ u ∈ τ, 0 < c u) : 0 ≤ starCoefficientMin τ hne c a := by
  unfold starCoefficientMin
  exact Finset.le_inf' hne _ fun u hu => div_nonneg (ha u) (hpos u hu).le

theorem starResidualCoefficients_nonneg (ha : ∀ w, 0 ≤ a w) (hc : IsConeCoefficients τ (toRatVec v) c) (hpos : ∀ u ∈ τ, 0 < c u) (w : Fin d → ℤ) :
    0 ≤ starResidualCoefficients τ hne c a w := by
  unfold starResidualCoefficients
  by_cases hw : w ∈ τ
  · have h1 : starCoefficientMin τ hne c a ≤ a w / c w := by
      unfold starCoefficientMin
      exact Finset.inf'_le _ hw
    rw [le_div_iff₀ (hpos w hw)] at h1
    linarith
  · rw [hc.2.1 w hw, mul_zero, sub_zero]
    exact ha w

theorem eq_starDecomposition (ha : IsConeCoefficients κ x a) (hc : IsConeCoefficients τ (toRatVec v) c) :
    x = starCoefficientMin τ hne c a • toRatVec v + ∑ w ∈ κ ∪ τ, starResidualCoefficients τ hne c a w • toRatVec w := by
  have hA : ∑ w ∈ κ ∪ τ, a w • toRatVec w = x := by
    rw [ha.2.2]
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro w _ hw
    rw [ha.2.1 w hw, zero_smul]
  have hC : ∑ w ∈ κ ∪ τ, c w • toRatVec w = toRatVec v := by
    rw [hc.2.2]
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro w _ hw
    rw [hc.2.1 w hw, zero_smul]
  simp only [starResidualCoefficients, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hA, hC]
  abel

theorem sse_mem_rationalCone {s : Finset (Fin d → ℤ)} {y : Fin d → ℚ} (e : (Fin d → ℤ) → ℚ)
    (he : ∀ w, 0 ≤ e w) (hy : y = ∑ w ∈ s, e w • toRatVec w) : y ∈ rationalCone s := by
  show ∃ c : (Fin d → ℤ) → ℚ, (∀ w, 0 ≤ c w) ∧ y = ∑ w ∈ s, c w • toRatVec w
  exact ⟨e, he, hy⟩

theorem sse_of_mem_rationalCone {s : Finset (Fin d → ℤ)} {y : Fin d → ℚ} (hy : y ∈ rationalCone s) :
    ∃ e : (Fin d → ℤ) → ℚ, (∀ w, 0 ≤ e w) ∧ y = ∑ w ∈ s, e w • toRatVec w := hy

theorem mem_cone_of_starDecomposition {σ : Finset (Fin d → ℤ)} (hc : IsConeCoefficients τ (toRatVec v) c) (hpos : ∀ u ∈ τ, 0 < c u)
    (ha : IsConeCoefficients κ x a) (h1 : 0 < starCoefficientMin τ hne c a → v ∈ σ) (h2 : ∀ w, starResidualCoefficients τ hne c a w ≠ 0 → w ∈ σ) :
    x ∈ rationalCone σ := by
  have hm0 : 0 ≤ starCoefficientMin τ hne c a := starCoefficientMin_nonneg ha.1 hpos
  have hdec := eq_starDecomposition (hne := hne) ha hc
  have e1 : ∑ w ∈ σ, (if w = v then starCoefficientMin τ hne c a else 0) • toRatVec w
      = starCoefficientMin τ hne c a • toRatVec v := by
    by_cases hvσ : v ∈ σ
    · simp [hvσ]
    · have hm : starCoefficientMin τ hne c a = 0 :=
        le_antisymm (not_lt.mp fun h => hvσ (h1 h)) hm0
      simp [hm]
  have l1 : ∑ w ∈ σ ∩ (κ ∪ τ), starResidualCoefficients τ hne c a w • toRatVec w
      = ∑ w ∈ σ, starResidualCoefficients τ hne c a w • toRatVec w := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro w hw hw'
    have hw'' : w ∉ κ ∪ τ := fun h => hw' (Finset.mem_inter.mpr ⟨hw, h⟩)
    rw [Finset.mem_union, not_or] at hw''
    simp only [starResidualCoefficients, ha.2.1 w hw''.1, hc.2.1 w hw''.2, mul_zero, sub_zero, zero_smul]
  have l2 : ∑ w ∈ σ ∩ (κ ∪ τ), starResidualCoefficients τ hne c a w • toRatVec w
      = ∑ w ∈ κ ∪ τ, starResidualCoefficients τ hne c a w • toRatVec w := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro w hw hw'
    by_cases hr : starResidualCoefficients τ hne c a w = 0
    · rw [hr, zero_smul]
    · exact absurd (Finset.mem_inter.mpr ⟨h2 w hr, hw⟩) hw'
  apply sse_mem_rationalCone (fun w => (if w = v then starCoefficientMin τ hne c a else 0) + starResidualCoefficients τ hne c a w)
  · intro w
    try dsimp only
    have := starResidualCoefficients_nonneg (hne := hne) ha.1 hc hpos w
    split_ifs <;> linarith
  · simp only [add_smul, Finset.sum_add_distrib]
    rw [e1, ← l1, l2]
    exact hdec

end

theorem sse_min_eq {τ : Finset (Fin d → ℤ)} {hne : τ.Nonempty} {c a : (Fin d → ℤ) → ℚ} {β : ℚ}
    (hpos : ∀ u ∈ τ, 0 < c u) (hge : ∀ u ∈ τ, β * c u ≤ a u) (hex : ∃ u ∈ τ, a u = β * c u) :
    starCoefficientMin τ hne c a = β := by
  unfold starCoefficientMin
  obtain ⟨u, hu, hau⟩ := hex
  apply le_antisymm
  · calc τ.inf' hne (fun u => a u / c u) ≤ a u / c u := Finset.inf'_le _ hu
      _ = β := by rw [hau, mul_div_assoc, div_self (hpos u hu).ne', mul_one]
  · exact Finset.le_inf' hne _ fun u hu => (le_div_iff₀ (hpos u hu)).mpr (hge u hu)

theorem sse_sum_split {ρ τ : Finset (Fin d → ℤ)} {b c : (Fin d → ℤ) → ℚ} (β : ℚ)
    (hc0 : ∀ w, w ∉ τ → c w = 0) :
    ∑ w ∈ ρ ∪ τ, ((if w ∈ ρ then b w else 0) + β * c w) • toRatVec w
      = ∑ w ∈ ρ, b w • toRatVec w + β • ∑ w ∈ τ, c w • toRatVec w := by
  have h1 : ∑ w ∈ ρ ∪ τ, (if w ∈ ρ then b w else 0) • toRatVec w = ∑ w ∈ ρ, b w • toRatVec w := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · exact Finset.sum_congr rfl fun w hw => by rw [if_pos hw]
    · intro w _ hw
      rw [if_neg hw, zero_smul]
  have h2 : ∑ w ∈ ρ ∪ τ, c w • toRatVec w = ∑ w ∈ τ, c w • toRatVec w := by
    rw [← Finset.sum_subset Finset.subset_union_right]
    intro w _ hw
    rw [hc0 w hw, zero_smul]
  rw [← h1, ← h2, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [add_smul, mul_smul]

theorem sse_caseA {τ σ' : Finset (Fin d → ℤ)} (hne : τ.Nonempty) {v : Fin d → ℤ} {c : (Fin d → ℤ) → ℚ}
    (hpos : ∀ u ∈ τ, 0 < c u) (hτσ : ¬ τ ⊆ σ') {x : Fin d → ℚ} (hx : x ∈ rationalCone σ') :
    ∃ a, IsConeCoefficients σ' x a ∧ (0 < starCoefficientMin τ hne c a → v ∈ σ') ∧
      ∀ w, starResidualCoefficients τ hne c a w ≠ 0 → w ∈ σ' := by
  obtain ⟨b, hb, hxb⟩ := sse_of_mem_rationalCone hx
  obtain ⟨u₀, hu₀, hu₀'⟩ := Finset.not_subset.mp hτσ
  have hm : starCoefficientMin τ hne c (fun w => if w ∈ σ' then b w else 0) = 0 := by
    apply sse_min_eq hpos
    · intro u _
      try dsimp only
      rw [zero_mul]
      split_ifs
      exacts [hb u, le_rfl]
    · refine ⟨u₀, hu₀, ?_⟩
      try dsimp only
      rw [if_neg hu₀', zero_mul]
  refine ⟨fun w => if w ∈ σ' then b w else 0, ?_, ?_, ?_⟩
  · unfold IsConeCoefficients
    refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
    · try dsimp only
      split_ifs
      exacts [hb w, le_rfl]
    · simp only [if_neg hw]
    · rw [hxb]
      exact Finset.sum_congr rfl fun w hw => by simp only [if_pos hw]
  · rw [hm]
    intro h
    exact absurd h (lt_irrefl 0)
  · intro w hw
    by_contra hwσ
    apply hw
    simp only [starResidualCoefficients, hm, zero_mul, sub_zero, if_neg hwσ]

theorem exists_cone_of_mem_starCone {S : SimplicialFan d} {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hτ : τ ∈ S.cones) (hne : τ.Nonempty)
    (hv : InRelativeInterior τ v) {c : (Fin d → ℤ) → ℚ} (hc : IsConeCoefficients τ (toRatVec v) c) (hpos : ∀ u ∈ τ, 0 < c u)
    {σ' : Finset (Fin d → ℤ)} (hσ' : σ' ∈ starCones S.cones τ v) {x : Fin d → ℚ} (hx : x ∈ rationalCone σ') :
    ∃ κ ∈ S.cones, ∃ a, IsConeCoefficients κ x a ∧ (0 < starCoefficientMin τ hne c a → v ∈ σ') ∧ ∀ w, starResidualCoefficients τ hne c a w ≠ 0 → w ∈ σ' := by
  simp only [starCones, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hσ'
  rcases hσ' with ⟨hσC, hτσ⟩ | ⟨ρ, ⟨hρC, hτρ, hρτ⟩, rfl⟩
  · obtain ⟨a, ha, h1, h2⟩ := sse_caseA hne hpos hτσ hx
    exact ⟨σ', hσC, a, ha, h1, h2⟩
  · by_cases hvρ : v ∈ ρ
    · rw [Finset.insert_eq_of_mem hvρ] at hx ⊢
      obtain ⟨a, ha, h1, h2⟩ := sse_caseA hne hpos hτρ hx
      exact ⟨ρ, hρC, a, ha, h1, h2⟩
    · obtain ⟨b, hb, hxb⟩ := sse_of_mem_rationalCone hx
      rw [Finset.sum_insert hvρ] at hxb
      obtain ⟨u₀, hu₀, hu₀'⟩ := Finset.not_subset.mp hτρ
      have hm : starCoefficientMin τ hne c (fun w => (if w ∈ ρ then b w else 0) + b v * c w) = b v := by
        apply sse_min_eq hpos
        · intro u _
          try dsimp only
          have h0 : 0 ≤ (if u ∈ ρ then b u else 0) := by
            split_ifs
            exacts [hb u, le_rfl]
          linarith
        · refine ⟨u₀, hu₀, ?_⟩
          try dsimp only
          rw [if_neg hu₀', zero_add]
      refine ⟨ρ ∪ τ, hρτ, fun w => (if w ∈ ρ then b w else 0) + b v * c w, ?_, ?_, ?_⟩
      · unfold IsConeCoefficients
        refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
        · have h0 : 0 ≤ (if w ∈ ρ then b w else 0) := by
            split_ifs
            exacts [hb w, le_rfl]
          exact add_nonneg h0 (mul_nonneg (hb v) (hc.1 w))
        · rw [Finset.mem_union, not_or] at hw
          simp only [if_neg hw.1, hc.2.1 w hw.2, mul_zero, add_zero]
        · try dsimp only
          rw [sse_sum_split (b v) hc.2.1, ← hc.2.2, hxb, add_comm]
      · intro _
        exact Finset.mem_insert_self v ρ
      · intro w hw
        rw [Finset.mem_insert]
        right
        by_contra hwρ
        apply hw
        simp only [starResidualCoefficients, hm, if_neg hwρ, zero_add, sub_self]

theorem sse_coeff_eq_zero {s : Finset (Fin d → ℤ)}
    (hs : LinearIndependent ℚ (fun w : (s : Set (Fin d → ℤ)) => toRatVec (w : Fin d → ℤ)))
    (e : (Fin d → ℤ) → ℚ) (he : ∑ w ∈ s, e w • toRatVec w = 0) : ∀ w ∈ s, e w = 0 :=
  (linearIndepOn_finset_iff (v := toRatVec (d := d))).mp hs e he

theorem sse_coeff_eq {S : SimplicialFan d} {κ κ' : Finset (Fin d → ℤ)} (hκ : κ ∈ S.cones) (hsub : κ' ⊆ κ)
    {x : Fin d → ℚ} {a b : (Fin d → ℤ) → ℚ} (ha : IsConeCoefficients κ x a)
    (hb : x = ∑ w ∈ κ', b w • toRatVec w) (w : Fin d → ℤ) :
    a w = if w ∈ κ' then b w else 0 := by
  have h1 : ∑ w ∈ κ, (if w ∈ κ' then b w else 0) • toRatVec w = ∑ w ∈ κ', b w • toRatVec w := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun w hw => by rw [if_pos hw]
    · intro w _ hw
      rw [if_neg hw, zero_smul]
  have hsum : ∑ w ∈ κ, (a w - if w ∈ κ' then b w else 0) • toRatVec w = 0 := by
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, h1, ← ha.2.2, ← hb, sub_self]
  by_cases hw : w ∈ κ
  · have := sse_coeff_eq_zero (S.linearIndependent κ hκ) _ hsum w hw
    exact sub_eq_zero.mp this
  · rw [ha.2.1 w hw, if_neg (fun h => hw (hsub h))]

theorem sse_coeff_unique {S : SimplicialFan d} {κ₁ κ₂ : Finset (Fin d → ℤ)} (h₁ : κ₁ ∈ S.cones) (h₂ : κ₂ ∈ S.cones)
    {x : Fin d → ℚ} {a₁ a₂ : (Fin d → ℤ) → ℚ} (ha₁ : IsConeCoefficients κ₁ x a₁)
    (ha₂ : IsConeCoefficients κ₂ x a₂) : a₁ = a₂ := by
  have hx : x ∈ rationalCone (κ₁ ∩ κ₂) := by
    rw [← S.cone_inter κ₁ h₁ κ₂ h₂]
    exact Set.mem_inter (sse_mem_rationalCone a₁ ha₁.1 ha₁.2.2) (sse_mem_rationalCone a₂ ha₂.1 ha₂.2.2)
  obtain ⟨b, -, hb⟩ := sse_of_mem_rationalCone hx
  funext w
  rw [sse_coeff_eq h₁ Finset.inter_subset_left ha₁ hb w, sse_coeff_eq h₂ Finset.inter_subset_right ha₂ hb w]

theorem sse_coeffs_of_relInt {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : InRelativeInterior τ v) :
    ∃ c, IsConeCoefficients τ (toRatVec v) c ∧ ∀ u ∈ τ, 0 < c u := by
  obtain ⟨c₀, hpos, hsum⟩ := hv
  refine ⟨fun w => if w ∈ τ then c₀ w else 0, ?_, fun u hu => ?_⟩
  · unfold IsConeCoefficients
    refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
    · try dsimp only
      split_ifs with hw
      exacts [(hpos w hw).le, le_rfl]
    · simp only [if_neg hw]
    · rw [hsum]
      exact Finset.sum_congr rfl fun w hw => by simp only [if_pos hw]
  · simp only [if_pos hu]
    exact hpos u hu

theorem sse_cone_mono {s t : Finset (Fin d → ℤ)} (hst : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  apply cone_subset_of_cast_mem
  intro u hu
  apply sse_mem_rationalCone (fun w => if w = u then 1 else 0)
  · intro w
    try dsimp only
    split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq', hst hu]

theorem cone_inter_of_mem_starCones {S : SimplicialFan d} {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hτ : τ ∈ S.cones) (hne : τ.Nonempty)
    (hv : InRelativeInterior τ v) {σ₁ σ₂ : Finset (Fin d → ℤ)} (h₁ : σ₁ ∈ starCones S.cones τ v)
    (h₂ : σ₂ ∈ starCones S.cones τ v) : rationalCone σ₁ ∩ rationalCone σ₂ = rationalCone (σ₁ ∩ σ₂) := by
  obtain ⟨c, hc, hpos⟩ := sse_coeffs_of_relInt hv
  ext x
  constructor
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨κ₁, hκ₁, a₁, ha₁, h₁m, h₁r⟩ := exists_cone_of_mem_starCone hτ hne hv hc hpos h₁ hx₁
    obtain ⟨κ₂, hκ₂, a₂, ha₂, h₂m, h₂r⟩ := exists_cone_of_mem_starCone hτ hne hv hc hpos h₂ hx₂
    have heq : a₁ = a₂ := sse_coeff_unique hκ₁ hκ₂ ha₁ ha₂
    subst heq
    exact mem_cone_of_starDecomposition (hne := hne) hc hpos ha₁
      (fun h => Finset.mem_inter.mpr ⟨h₁m h, h₂m h⟩)
      (fun w hw => Finset.mem_inter.mpr ⟨h₁r w hw, h₂r w hw⟩)
  · intro hx
    exact Set.mem_inter (sse_cone_mono Finset.inter_subset_left hx) (sse_cone_mono Finset.inter_subset_right hx)

theorem starSubdivision_exists : StarSubdivisionExists := by
  unfold StarSubdivisionExists
  intro d S τ v hτ hne hprim hv
  obtain ⟨c, hc, hpos⟩ := sse_coeffs_of_relInt hv
  refine ⟨⟨starCones S.cones τ v, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro σ hσ T hT
    simp only [starCones, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hσ ⊢
    rcases hσ with ⟨hσC, hτσ⟩ | ⟨ρ, ⟨hρC, hτρ, hρτ⟩, rfl⟩
    · exact Or.inl ⟨S.subset_mem σ hσC T hT, fun h => hτσ (h.trans hT)⟩
    · by_cases hvT : v ∈ T
      · have hEρ : T.erase v ⊆ ρ := fun w hw => by
          obtain ⟨hwv, hwT⟩ := Finset.mem_erase.mp hw
          exact (Finset.mem_insert.mp (hT hwT)).resolve_left hwv
        exact Or.inr ⟨T.erase v, ⟨S.subset_mem ρ hρC _ hEρ, fun h => hτρ (h.trans hEρ),
          S.subset_mem _ hρτ _ (Finset.union_subset_union hEρ (Finset.Subset.refl τ))⟩, Finset.insert_erase hvT⟩
      · have hTρ : T ⊆ ρ := fun w hw =>
          (Finset.mem_insert.mp (hT hw)).resolve_left (fun h => hvT (h ▸ hw))
        exact Or.inl ⟨S.subset_mem ρ hρC T hTρ, fun h => hτρ (h.trans hTρ)⟩
  · intro σ hσ
    simp only [starCones, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hσ
    rcases hσ with ⟨hσC, -⟩ | ⟨ρ, ⟨hρC, hτρ, hρτ⟩, rfl⟩
    · exact S.linearIndependent σ hσC
    · by_cases hvρ : v ∈ ρ
      · rw [Finset.insert_eq_of_mem hvρ]
        exact S.linearIndependent ρ hρC
      · apply linearIndependent_of_coeff_eq_zero
        intro e he
        rw [Finset.sum_insert hvρ] at he
        obtain ⟨u₀, hu₀, hu₀'⟩ := Finset.not_subset.mp hτρ
        have hz := sse_coeff_eq_zero (S.linearIndependent _ hρτ) (fun w => (if w ∈ ρ then e w else 0) + e v * c w)
          (by
            try dsimp only
            rw [sse_sum_split (e v) hc.2.1, ← hc.2.2, add_comm]
            exact he)
        have hev : e v = 0 := by
          have h0 := hz u₀ (Finset.mem_union_right _ hu₀)
          simp only [if_neg hu₀', zero_add] at h0
          rcases mul_eq_zero.mp h0 with h | h
          · exact h
          · exact absurd h (hpos u₀ hu₀).ne'
        intro w hw
        rcases Finset.mem_insert.mp hw with h | hwρ
        · rw [h]
          exact hev
        · have h0 := hz w (Finset.mem_union_left _ hwρ)
          simpa [if_pos hwρ, hev] using h0
  · intro σ hσ w hw
    simp only [starCones, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hσ
    rcases hσ with ⟨hσC, -⟩ | ⟨ρ, ⟨hρC, -, -⟩, rfl⟩
    · exact S.isPrimitive σ hσC w hw
    · rcases Finset.mem_insert.mp hw with h | hwρ
      · rw [h]
        exact hprim
      · exact S.isPrimitive ρ hρC w hwρ
  · intro σ₁ h₁ σ₂ h₂
    exact cone_inter_of_mem_starCones hτ hne hv h₁ h₂

end Desingularization.WeakFactorization.Fans
