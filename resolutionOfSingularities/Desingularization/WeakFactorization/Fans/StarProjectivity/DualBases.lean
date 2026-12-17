import Desingularization.WeakFactorization.Fans.ProjectionDesingularizationProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.StarProjectivity
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {d : ℕ}

lemma mem_cone_iff {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  exact Iff.rfl

lemma cast_mem_cone {s : Finset (Fin d → ℤ)} {w : Fin d → ℤ} (hw : w ∈ s) : toRatVec w ∈ rationalCone s := by
  refine mem_cone_iff.2 ⟨fun v => if v = w then 1 else 0, fun v => by by_cases h : v = w <;> simp [h], ?_⟩
  simp [ite_smul, hw]

lemma zero_mem_cone (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s := by
  exact mem_cone_iff.2 ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

lemma add_mem_cone {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) :
    x + y ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  obtain ⟨c', hc', rfl⟩ := mem_cone_iff.1 hy
  refine mem_cone_iff.2 ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), ?_⟩
  rw [← Finset.sum_add_distrib]
  simp only [add_smul]

lemma smul_mem_cone {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone s) {t : ℚ} (ht : 0 ≤ t) :
    t • x ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  refine mem_cone_iff.2 ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  rw [Finset.smul_sum]
  simp only [mul_smul]

lemma sum_smul_mem_cone {ι : Type*} (s : Finset (Fin d → ℤ)) (I : Finset ι) (t : ι → ℚ) (y : ι → Fin d → ℚ)
    (ht : ∀ i ∈ I, 0 ≤ t i) (hy : ∀ i ∈ I, y i ∈ rationalCone s) : ∑ i ∈ I, t i • y i ∈ rationalCone s := by
  exact Finset.sum_induction _ (· ∈ rationalCone s) (fun a b ha hb => add_mem_cone ha hb) (zero_mem_cone s)
    (fun i hi => smul_mem_cone (hy i hi) (ht i hi))

lemma cone_subset_of_generators {s t : Finset (Fin d → ℤ)} (h : ∀ w ∈ s, toRatVec w ∈ rationalCone t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  exact sum_smul_mem_cone t s c toRatVec (fun i _ => hc i) h

lemma cone_mono {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t := by
  exact cone_subset_of_generators (fun w hw => cast_mem_cone (h hw))

lemma sum_mem_cone_of_coeff_eq_zero_off {s t : Finset (Fin d → ℤ)} (c : (Fin d → ℤ) → ℚ) (hc : ∀ v, 0 ≤ c v)
    (h0 : ∀ w ∈ s, w ∉ t → c w = 0) : ∑ w ∈ s, c w • toRatVec w ∈ rationalCone t := by
  refine Finset.sum_induction _ (· ∈ rationalCone t) (fun a b ha hb => add_mem_cone ha hb) (zero_mem_cone t) ?_
  intro w hw
  by_cases hwt : w ∈ t
  · exact smul_mem_cone (cast_mem_cone hwt) (hc w)
  · rw [h0 w hw hwt, zero_smul]
    exact zero_mem_cone t

lemma linearMap_sum_smul {ι : Type*} (ℓ : (Fin d → ℚ) →ₗ[ℚ] ℚ) (I : Finset ι) (c : ι → ℚ) (y : ι → Fin d → ℚ) :
    ℓ (∑ i ∈ I, c i • y i) = ∑ i ∈ I, c i * ℓ (y i) := by
  simp only [map_sum, map_smul, smul_eq_mul]

def HasDual (s : Finset (Fin d → ℤ)) : Prop :=
  ∀ g : (Fin d → ℤ) → ℚ, ∃ ℓ : (Fin d → ℚ) →ₗ[ℚ] ℚ, ∀ w ∈ s, ℓ (toRatVec w) = g w

lemma hasDual_of_linearIndependent {s : Finset (Fin d → ℤ)}
    (hs : LinearIndependent ℚ (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ))) : HasDual s := by
  intro g
  let f : Submodule.span ℚ (Set.range (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ))) →ₗ[ℚ] ℚ :=
    (Finsupp.linearCombination ℚ (fun v : (s : Set (Fin d → ℤ)) => g v)) ∘ₗ hs.repr
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend f
  refine ⟨ℓ, fun w hw => ?_⟩
  have hmem : toRatVec w ∈ Submodule.span ℚ (Set.range (fun v : (s : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ))) :=
    Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
  have key := LinearMap.congr_fun hℓ ⟨toRatVec w, hmem⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at key
  rw [key]
  simp only [f, LinearMap.comp_apply, hs.repr_eq_single ⟨w, hw⟩ ⟨toRatVec w, hmem⟩ rfl,
    Finsupp.linearCombination_single, one_smul]

lemma SimplicialFan.hasDual (S : SimplicialFan d) {σ} (hσ : σ ∈ S.cones) : HasDual σ := by
  exact hasDual_of_linearIndependent (S.linearIndependent σ hσ)

lemma RegularFan.hasDual {m : ℕ} (Δ : RegularFan m) {σ} (hσ : σ ∈ Δ.cones) : HasDual σ := by
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  let ι : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℚ) :=
    LinearMap.pi (fun i => (Int.castAddHom ℚ).toIntLinearMap ∘ₗ LinearMap.proj i)
  have hι : ι.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    funext i
    have := congrFun hv i
    simpa [ι] using this
  have hZ : LinearIndependent ℤ (ι ∘ b) := b.linearIndependent.map' ι hι
  have hQ : LinearIndependent ℚ (ι ∘ b) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZ
  have hpre : ∀ v : (σ : Set (Fin m → ℤ)), ∃ i, b i = v := fun v => hb v.2
  choose e he using hpre
  have he_inj : Function.Injective e := by
    intro v v' h
    apply Subtype.ext
    rw [← he v, ← he v', h]
  have := hQ.comp e he_inj
  refine hasDual_of_linearIndependent ?_
  convert this using 1
  funext v
  simp only [Function.comp_apply, he v]
  rfl

lemma mem_face_of_sum_mem_of_hasDual {ι : Type*} {σ₁ γ : Finset (Fin d → ℤ)} (hγ : γ ⊆ σ₁) (hd : HasDual σ₁) (I : Finset ι)
    (t : ι → ℚ) (y : ι → Fin d → ℚ) (ht : ∀ i ∈ I, 0 < t i) (hy : ∀ i ∈ I, y i ∈ rationalCone σ₁)
    (hs : ∑ i ∈ I, t i • y i ∈ rationalCone γ) : ∀ i ∈ I, y i ∈ rationalCone γ := by
  obtain ⟨ℓ, hℓ⟩ := hd (fun w => if w ∈ γ then 0 else 1)
  have hg : ∀ w ∈ σ₁, 0 ≤ ℓ (toRatVec w) := by
    intro w hw
    rw [hℓ w hw]
    split_ifs <;> norm_num
  have hℓnn : ∀ z ∈ rationalCone σ₁, 0 ≤ ℓ z := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hz
    rw [linearMap_sum_smul ℓ σ₁ c toRatVec]
    exact Finset.sum_nonneg fun w hw => mul_nonneg (hc w) (hg w hw)
  have hℓγ : ∀ z ∈ rationalCone γ, ℓ z = 0 := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hz
    rw [linearMap_sum_smul ℓ γ c toRatVec]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [hℓ w (hγ hw), if_pos hw, mul_zero]
  have hsum := hℓγ _ hs
  rw [linearMap_sum_smul ℓ I t y] at hsum
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (ht i hi).le (hℓnn _ (hy i hi)))).1 hsum
  intro i hi
  have hzero : ℓ (y i) = 0 := (mul_eq_zero.1 (hall i hi)).resolve_left (ht i hi).ne'
  obtain ⟨c, hc, hci⟩ := mem_cone_iff.1 (hy i hi)
  rw [hci, linearMap_sum_smul ℓ σ₁ c toRatVec] at hzero
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg
    (fun w hw => mul_nonneg (hc w) (hg w hw))).1 hzero
  rw [hci]
  refine sum_mem_cone_of_coeff_eq_zero_off c hc (fun w hw hwγ => ?_)
  have hw0 := hterms w hw
  rw [hℓ w hw, if_neg hwγ, mul_one] at hw0
  exact hw0

lemma mem_face_of_sum_mem_regularFan {m : ℕ} (Δ : RegularFan m) {σ₀ σ₁} (h₀ : σ₀ ∈ Δ.cones) (h₁ : σ₁ ∈ Δ.cones) {ι : Type*} (I : Finset ι)
    (t : ι → ℚ) (y : ι → Fin m → ℚ) (ht : ∀ i ∈ I, 0 < t i) (hy : ∀ i ∈ I, y i ∈ rationalCone σ₁)
    (hs : ∑ i ∈ I, t i • y i ∈ rationalCone σ₀) : ∀ i ∈ I, y i ∈ rationalCone σ₀ := by
  have hs₁ : ∑ i ∈ I, t i • y i ∈ rationalCone σ₁ :=
    sum_smul_mem_cone σ₁ I t y (fun i hi => (ht i hi).le) hy
  have hint : ∑ i ∈ I, t i • y i ∈ rationalCone (σ₀ ∩ σ₁) := by
    rw [← Δ.cone_inter σ₀ h₀ σ₁ h₁]
    exact ⟨hs, hs₁⟩
  intro i hi
  exact cone_mono Finset.inter_subset_left
    (mem_face_of_sum_mem_of_hasDual Finset.inter_subset_right (RegularFan.hasDual Δ h₁) I t y ht hy hint i hi)

variable {m : ℕ}

lemma projection_eq_funLeft (x : Fin (m + 1) → ℚ) : projRat x = LinearMap.funLeft ℚ ℚ Fin.castSucc x := rfl

lemma projection_sum_smul {ι : Type*} (I : Finset ι) (c : ι → ℚ) (y : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ I, c i • y i) = ∑ i ∈ I, c i • projRat (y i) := by
  simp only [projection_eq_funLeft, map_sum, map_smul]

def LiesOver (σ₀ : Finset (Fin m → ℤ)) (σ : Finset (Fin (m + 1) → ℤ)) : Prop := projRat '' rationalCone σ ⊆ rationalCone σ₀

lemma liesOver_of_generators {σ₀ : Finset (Fin m → ℤ)} {σ : Finset (Fin (m + 1) → ℤ)}
    (h : ∀ w ∈ σ, projRat (toRatVec w) ∈ rationalCone σ₀) : LiesOver σ₀ σ := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  rw [projection_sum_smul σ c toRatVec]
  exact sum_smul_mem_cone σ₀ σ c _ (fun i _ => hc i) h

lemma projection_mem_cone_of_liesOver {σ₀ : Finset (Fin m → ℤ)} {σ : Finset (Fin (m + 1) → ℤ)} (h : LiesOver σ₀ σ) {w} (hw : w ∈ σ) :
    projRat (toRatVec w) ∈ rationalCone σ₀ := by
  exact h ⟨_, cast_mem_cone hw, rfl⟩

lemma exists_face_liesOver_of_mem_cone (Δ₀ : RegularFan m) (T : SimplicialFan (m + 1))
    (hl : ∀ σ ∈ T.cones, ∃ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀) {σ₀} (h₀ : σ₀ ∈ Δ₀.cones) {β}
    (hβ : β ∈ T.cones) {x} (hx : x ∈ rationalCone β) (hp : projRat x ∈ rationalCone σ₀) :
    ∃ γ ⊆ β, x ∈ rationalCone γ ∧ LiesOver σ₀ γ := by
  obtain ⟨σ₁, h₁, hsub⟩ := hl β hβ
  obtain ⟨c, hc, rfl⟩ := mem_cone_iff.1 hx
  have hoff : ∀ w ∈ β, w ∉ β.filter (fun w => 0 < c w) → c w = 0 := fun w hw hwγ =>
    le_antisymm (not_lt.1 fun hpos => hwγ (Finset.mem_filter.2 ⟨hw, hpos⟩)) (hc w)
  have hproj : ∑ w ∈ β.filter (fun w => 0 < c w), c w • projRat (toRatVec w) ∈ rationalCone σ₀ := by
    rw [Finset.sum_filter_of_ne]
    · rw [← projection_sum_smul β c toRatVec]
      exact hp
    · intro w _ hne
      exact lt_of_le_of_ne (hc w) (fun h => hne (by rw [← h, zero_smul]))
  have hface := mem_face_of_sum_mem_regularFan Δ₀ h₀ h₁ (β.filter (fun w => 0 < c w)) c
    (fun w => projRat (toRatVec w)) (fun w hw => (Finset.mem_filter.1 hw).2)
    (fun w hw => hsub ⟨_, cast_mem_cone (Finset.mem_filter.1 hw).1, rfl⟩) hproj
  exact ⟨β.filter (fun w => 0 < c w), Finset.filter_subset _ _, sum_mem_cone_of_coeff_eq_zero_off c hc hoff,
    liesOver_of_generators hface⟩

lemma add_mul_neg_of_le {a b e e' : ℚ} (ha : a < 0) (h : a + e * b < 0) (he' : 0 < e') (hle : e' ≤ e) :
    a + e' * b < 0 := by
  rcases le_or_gt 0 b with hb | hb
  · have := mul_le_mul_of_nonneg_right hle hb
    linarith
  · have := mul_neg_of_pos_of_neg he' hb
    linarith

lemma exists_pos_add_mul_neg_single {a b : ℚ} (ha : a < 0) : ∃ e : ℚ, 0 < e ∧ a + e * b < 0 := by
  by_cases hb : b ≤ 0
  · exact ⟨1, one_pos, by linarith⟩
  · replace hb := not_le.1 hb
    refine ⟨-a / (2 * b), div_pos (by linarith) (by linarith), ?_⟩
    have h2 : -a / (2 * b) * b = -a / 2 := by
      rw [div_mul_eq_mul_div, mul_comm 2 b, mul_comm (-a) b, mul_div_mul_left _ _ (ne_of_gt hb)]
    linarith

lemma exists_pos_add_mul_neg {ι : Type*} (s : Finset ι) (a b : ι → ℚ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ i ∈ s, a i < 0 → a i + ε * b i < 0 := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro j s hj ih
  obtain ⟨ε, hε, hs⟩ := ih
  by_cases haj : a j < 0
  · obtain ⟨e, he, hje⟩ := exists_pos_add_mul_neg_single (b := b j) haj
    refine ⟨min ε e, lt_min hε he, fun i hi hai => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact add_mul_neg_of_le hai hje (lt_min hε he) (min_le_right _ _)
    · exact add_mul_neg_of_le hai (hs i hi hai) (lt_min hε he) (min_le_left _ _)
  · refine ⟨ε, hε, fun i hi hai => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact absurd hai haj
    · exact hs i hi hai

end Desingularization.WeakFactorization.Fans.StarProjectivity
