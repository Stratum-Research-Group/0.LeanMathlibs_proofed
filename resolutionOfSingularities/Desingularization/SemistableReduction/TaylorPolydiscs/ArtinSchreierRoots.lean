import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralWithZeroConstantCoeff
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers

section
variable {α β : Type*}

lemma encard_le_mul_of_mapsTo {S : Set α} {T : Set β} (f : α → β) (hf : Set.MapsTo f S T) {a b : ℕ}
    (hT : T.encard ≤ a) (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.encard ≤ b) : S.encard ≤ a * b := by
  classical
  have hTf : T.Finite := Set.finite_of_encard_le_coe hT
  have hS : S ⊆ ⋃ y ∈ hTf.toFinset, {x ∈ S | f x = y} := by
    intro x hx
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    exact ⟨f x, hf hx, hx, rfl⟩
  calc S.encard ≤ (⋃ y ∈ hTf.toFinset, {x ∈ S | f x = y}).encard := Set.encard_le_encard hS
    _ ≤ ∑ y ∈ hTf.toFinset, {x ∈ S | f x = y}.encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ y ∈ hTf.toFinset, (b : ℕ∞) := Finset.sum_le_sum fun y hy =>
        hfib y (hTf.mem_toFinset.1 hy)
    _ = (hTf.toFinset.card : ℕ∞) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = T.encard * b := by rw [hTf.encard_eq_coe_toFinset_card]
    _ ≤ a * b := by gcongr

lemma encard_eq_mul_of_mapsTo {S : Set α} {T : Set β} (f : α → β) (hf : Set.MapsTo f S T) {a b : ℕ}
    (hT : T.encard = a) (hfib : ∀ y ∈ T, {x ∈ S | f x = y}.encard = b) : S.encard = a * b := by
  classical
  have hTf : T.Finite := Set.finite_of_encard_le_coe hT.le
  have hS' : S = ⋃ y ∈ T, {x ∈ S | f x = y} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨f x, hf hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hd : T.PairwiseDisjoint fun y => {x ∈ S | f x = y} := by
    intro y _ y' _ hne
    exact Set.disjoint_left.2 fun x hx hx' => hne (hx.2.symm.trans hx'.2)
  rw [hS', hTf.encard_biUnion hd, finsum_mem_congr rfl hfib,
    finsum_mem_eq_finite_toFinset_sum _ hTf, Finset.sum_const, nsmul_eq_mul,
    ← hTf.encard_eq_coe_toFinset_card, hT]

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_le_norm_sub_of_norm_lt {a b : H} (h : ‖b‖ < ‖a‖) : ‖a‖ ≤ ‖a - b‖ := by
  by_contra hc
  push Not at hc
  have := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at this
  exact absurd this (not_le.2 (max_lt hc h))

theorem norm_artinSchreier_root_le {p : ℕ} (hp : 2 ≤ p) {π y : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖y ^ p - π ^ (p - 1) * y‖ ≤ c) : ‖y‖ ≤ max ‖π‖ (c ^ ((p : ℝ)⁻¹)) := by
  by_contra hlt
  push Not at hlt
  have h1 : ‖π‖ < ‖y‖ := (le_max_left _ _).trans_lt hlt
  have h2 : c ^ ((p : ℝ)⁻¹) < ‖y‖ := (le_max_right _ _).trans_lt hlt
  have hy0 : 0 < ‖y‖ := (norm_nonneg _).trans_lt h1
  have hp0 : p ≠ 0 := by omega
  have hlt2 : ‖π ^ (p - 1) * y‖ < ‖y ^ p‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖π‖ ^ (p - 1) * ‖y‖ < ‖y‖ ^ (p - 1) * ‖y‖ :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h1 (norm_nonneg _) (by omega)) hy0
      _ = ‖y‖ ^ p := by rw [← pow_succ]; congr 1; omega
  have h3 := (norm_le_norm_sub_of_norm_lt hlt2).trans h
  rw [norm_pow] at h3
  have h4 : c < ‖y‖ ^ p := by
    calc c = (c ^ ((p : ℝ)⁻¹)) ^ p := (Real.rpow_inv_natCast_pow hc hp0).symm
      _ < ‖y‖ ^ p := pow_lt_pow_left₀ h2 (Real.rpow_nonneg hc _) hp0
  linarith

lemma max_norm_rpow_inv_lt_one {p : ℕ} (hp : 2 ≤ p) {π : H} (hπ : ‖π‖ < 1) {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    max ‖π‖ (c ^ ((p : ℝ)⁻¹)) < 1 :=
  max_lt hπ (Real.rpow_lt_one hc hc1 (inv_pos.2 (by exact_mod_cast (by omega : 0 < p))))

lemma norm_lt_one_of_artinSchreier_root {p : ℕ} (hp : 2 ≤ p) {π y d : H} (hπ : ‖π‖ < 1) (hd : ‖d‖ < 1)
    (h : y ^ p - π ^ (p - 1) * y = d) : ‖y‖ < 1 :=
  (norm_artinSchreier_root_le hp (norm_nonneg d) (h ▸ le_rfl)).trans_lt (max_norm_rpow_inv_lt_one hp hπ (norm_nonneg d) hd)

theorem norm_sub_eq_of_artinSchreier_eq {p : ℕ} [Fact p.Prime] [CharP H p] {π y y' : H}
    (h : y ^ p - π ^ (p - 1) * y = y' ^ p - π ^ (p - 1) * y') (hne : y ≠ y') : ‖y - y'‖ = ‖π‖ := by
  have hp := (Fact.out : p.Prime).two_le
  set d := y - y' with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have e1 : d ^ p = π ^ (p - 1) * d := by
    rw [hd, sub_pow_char]; linear_combination h
  have e2 : d ^ (p - 1) = π ^ (p - 1) := by
    have : d ^ p = d ^ (p - 1) * d := by rw [← pow_succ]; congr 1; omega
    rw [this] at e1
    exact mul_right_cancel₀ hd0 e1
  have e3 : ‖d‖ ^ (p - 1) = ‖π‖ ^ (p - 1) := by rw [← norm_pow, ← norm_pow, e2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 e3

noncomputable def artinSchreierPoly (p : ℕ) (π d : H) : H[X] := X ^ p - C (π ^ (p - 1)) * X - C d

lemma eval_artinSchreierPoly (p : ℕ) (π d y : H) : (artinSchreierPoly p π d).eval y = y ^ p - π ^ (p - 1) * y - d := by
  simp [artinSchreierPoly]

lemma natDegree_artinSchreierPoly {p : ℕ} (hp : 2 ≤ p) (π d : H) : (artinSchreierPoly p π d).natDegree = p := by
  unfold artinSchreierPoly
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt, sub_eq_add_neg,
    natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  · rw [natDegree_neg, natDegree_X_pow]
    exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by omega)
  · rw [natDegree_neg, natDegree_C, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    · omega
    · rw [natDegree_neg, natDegree_X_pow]
      exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans_lt (by omega)

lemma artinSchreierPoly_ne_zero {p : ℕ} (hp : 2 ≤ p) (π d : H) : artinSchreierPoly p π d ≠ 0 := by
  intro h
  have := natDegree_artinSchreierPoly hp π d
  rw [h, natDegree_zero] at this; omega

lemma separable_artinSchreierPoly {p : ℕ} [Fact p.Prime] [CharP H p] {π : H} (hπ : π ≠ 0) (d : H) :
    (artinSchreierPoly p π d).Separable := by
  rw [separable_def]
  have hder : derivative (artinSchreierPoly p π d) = C (-(π ^ (p - 1))) := by
    simp [artinSchreierPoly, derivative_X_pow, CharP.cast_eq_zero, -map_pow]
  rw [hder]
  exact ⟨0, C (-(π ^ (p - 1)))⁻¹, by
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (neg_ne_zero.2 (pow_ne_zero _ hπ)), C_1]⟩

end

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]

def artinSchreierMap (p : ℕ) (a : Fin j) (π : H) (y : Fin j → H) : Fin j → H :=
  fun m => if m = a then y a ^ p - π ^ (p - 1) * y a else y m

lemma inOpenPolydisc_artinSchreierMap {p : ℕ} (hp : 2 ≤ p) {a : Fin j} {π : H} (hπ : ‖π‖ < 1) {y : Fin j → H}
    (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (artinSchreierMap p a π y) := by
  intro m
  unfold artinSchreierMap
  split_ifs with hm
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hy a) (by omega)
    · rw [norm_neg, norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
        (pow_lt_one₀ (norm_nonneg _) hπ (by omega)) (hy a).le
  · exact hy m

lemma encard_preimage_artinSchreierMap_le {p : ℕ} (hp : 2 ≤ p) (a : Fin j) (π : H) (t : Fin j → H) :
    {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t}.encard ≤ p := by
  classical
  have hmaps : Set.MapsTo (fun y : Fin j → H => y a) {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t}
      ((artinSchreierPoly p π (t a)).roots.toFinset : Set H) := by
    rintro y ⟨_, hy⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots (artinSchreierPoly_ne_zero hp _ _), IsRoot, eval_artinSchreierPoly, ← hy]
    simp [artinSchreierMap]
  have hinj : Set.InjOn (fun y : Fin j → H => y a) {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t} := by
    rintro y ⟨_, hy⟩ y' ⟨_, hy'⟩ (e : y a = y' a)
    funext m
    by_cases hm : m = a
    · rw [hm, e]
    · have h1 := congrFun hy m; have h2 := congrFun hy' m
      simp only [artinSchreierMap, if_neg hm] at h1 h2
      rw [h1, h2]
  refine (Set.encard_le_encard_of_injOn hmaps hinj).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_artinSchreierPoly hp π (t a)).le)

lemma encard_preimage_artinSchreierMap_eq_of_isAlgClosed {p : ℕ} [Fact p.Prime] [CharP H p] [IsAlgClosed H] (a : Fin j) {π : H}
    (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {t : Fin j → H} (ht : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc t) :
    {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t}.encard = p := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have hinj : Set.InjOn (fun y : Fin j → H => y a) {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t} := by
    rintro y ⟨_, hy⟩ y' ⟨_, hy'⟩ (e : y a = y' a)
    funext m
    by_cases hm : m = a
    · rw [hm, e]
    · have h1 := congrFun hy m; have h2 := congrFun hy' m
      simp only [artinSchreierMap, if_neg hm] at h1 h2
      rw [h1, h2]
  have himg : (fun y : Fin j → H => y a) '' {y | Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y ∧ artinSchreierMap p a π y = t} =
      ((artinSchreierPoly p π (t a)).roots.toFinset : Set H) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots (artinSchreierPoly_ne_zero hp _ _), IsRoot, eval_artinSchreierPoly, sub_eq_zero]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      have := congrFun hy a
      simpa [artinSchreierMap] using this
    · intro hr
      refine ⟨Function.update t a r, ⟨fun m => ?_, ?_⟩, by simp⟩
      · by_cases hm : m = a
        · subst hm; simpa using norm_lt_one_of_artinSchreier_root hp hπ (ht m) hr
        · simpa [Function.update_of_ne hm] using ht m
      · funext m
        by_cases hm : m = a
        · subst hm; simpa [artinSchreierMap] using hr
        · simp [artinSchreierMap, hm]
  rw [← hinj.encard_image, himg, Set.encard_coe_eq_coe_finsetCard,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_artinSchreierPoly hπ0 _)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_artinSchreierPoly hp]

end
end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers
