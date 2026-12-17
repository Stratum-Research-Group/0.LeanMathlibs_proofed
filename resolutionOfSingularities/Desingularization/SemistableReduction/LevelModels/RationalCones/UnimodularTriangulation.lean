import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.LevelModels.UnimodularSimplices.RationalConeSpan
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RationalExtension

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

def IsFullDimensional {r : ℕ} (V : Finset (Fin r → ℤ)) : Prop :=
  ∀ x : Fin r → ℤ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (V : Set (Fin r → ℤ))

theorem map_eq_sum_mul_of_toQ_eq_sum {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (s : Finset (Fin r → ℤ)) (a : (Fin r → ℤ) → ℚ)
    (n : Fin r → ℤ) (h : toRatVec n = ∑ v ∈ s, a v • (fun i => (v i : ℚ))) :
    (φ n : ℚ) = ∑ v ∈ s, a v * (φ v : ℚ) := by
  have h1 := congrArg (Desingularization.SemistableReduction.RationalConeComplexes.ratExtendForm φ) h
  rw [map_sum, Desingularization.SemistableReduction.RationalConeComplexes.ratExtendForm_toRatVec] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  exact Desingularization.SemistableReduction.RationalConeComplexes.ratExtendForm_toRatVec φ v

theorem exists_smul_mem_span_of_smul_mem_span {r : ℕ} (V s : Finset (Fin r → ℤ))
    (h : ∀ v ∈ V, ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ Submodule.span ℤ (s : Set (Fin r → ℤ))) :
    ∃ A : ℤ, A ≠ 0 ∧ ∀ y ∈ Submodule.span ℤ (V : Set (Fin r → ℤ)),
      A • y ∈ Submodule.span ℤ (s : Set (Fin r → ℤ)) := by
  classical
  choose! a ha using h
  refine ⟨∏ v ∈ V, a v, Finset.prod_ne_zero_iff.2 fun v hv => (ha v hv).1, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem v hv =>
    have hv' : v ∈ V := hv
    rw [← Finset.mul_prod_erase V a hv', mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (ha v hv').2
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul b x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

theorem mem_span_of_maximal_of_dvd {r : ℕ} {V : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (h : IsUnimodularTriangulation V ℓ c T) (hV : IsFullDimensional V)
    {s : Finset (Fin r → ℤ)} (hs : s ∈ T) (hmax : ∀ t ∈ T, s ⊆ t → t = s) (x : Fin r → ℤ)
    (hx : (c : ℤ) ∣ ℓ x) : x ∈ Submodule.span ℤ (s : Set (Fin r → ℤ)) := by
  obtain ⟨A, hA, hAs⟩ := exists_smul_mem_span_of_smul_mem_span V s (Desingularization.SemistableReduction.RationalConeComplexes.exists_zsmul_mem_span_of_maximal_simplex V ℓ c T h s hs hmax)
  obtain ⟨a, ha, hax⟩ := hV x
  refine (h.2.1 s hs).2.2.2 x (A * a) hx (mul_ne_zero hA ha) ?_
  rw [mul_smul]
  exact hAs _ hax

theorem exists_dualForms_of_isUnimodularTriangulation {r : ℕ} {V : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (h : IsUnimodularTriangulation V ℓ c T) (hV : IsFullDimensional V) (hc : 1 ≤ c)
    {s : Finset (Fin r → ℤ)} (hs : s ∈ T) (hmax : ∀ t ∈ T, s ⊆ t → t = s) :
    ∃ X : (Fin r → ℤ) → ((Fin r → ℤ) →+ ℤ),
      (∀ n, (c : ℤ) • n = ∑ v ∈ s, X v n • v) ∧
      (∀ v ∈ s, ∀ w ∈ s, X v w = if v = w then (c : ℤ) else 0) ∧
      (∀ n, ∑ v ∈ s, X v n = ℓ n) ∧
      (∀ (φ : (Fin r → ℤ) →+ ℤ) n, (c : ℤ) * φ n = ∑ v ∈ s, X v n * φ v) ∧
      (∀ n, (c : ℤ) ∣ ℓ n → ∀ v ∈ s, (c : ℤ) ∣ X v n) ∧
      (∀ n, toRatVec n ∈ rationalCone s ↔ ∀ v ∈ s, 0 ≤ X v n) := by
  classical
  have hli : LinearIndependent ℤ (fun v : s => (v : Fin r → ℤ)) := (h.2.1 s hs).2.2.1
  have hht : ∀ v ∈ s, ℓ v = c := (h.2.1 s hs).2.1
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hrange : Set.range (fun v : s => (v : Fin r → ℤ)) = (s : Set (Fin r → ℤ)) := by
    ext x; simp
  have hmem : ∀ n : Fin r → ℤ, ((c : ℤ) • (LinearMap.id : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ))) n ∈
      Submodule.span ℤ (Set.range (fun v : s => (v : Fin r → ℤ))) := by
    intro n
    rw [hrange]
    refine mem_span_of_maximal_of_dvd h hV hs hmax _ ?_
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_zsmul, smul_eq_mul]
    exact Dvd.intro _ rfl
  let F : (Fin r → ℤ) →ₗ[ℤ] (s →₀ ℤ) :=
    hli.repr ∘ₗ LinearMap.codRestrict _ ((c : ℤ) • (LinearMap.id : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ))) hmem
  let X : (Fin r → ℤ) → ((Fin r → ℤ) →+ ℤ) := fun v =>
    if hv : v ∈ s then ((Finsupp.lapply (⟨v, hv⟩ : s) : (s →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ F).toAddMonoidHom else 0
  have hX : ∀ (v : Fin r → ℤ) (hv : v ∈ s) n, X v n = F n ⟨v, hv⟩ := by
    intro v hv n
    simp only [X, dif_pos hv]
    rfl
  have h1 : ∀ n, (c : ℤ) • n = ∑ v ∈ s, X v n • v := by
    intro n
    have e2 : (Finsupp.linearCombination ℤ (fun v : s => (v : Fin r → ℤ))) (F n) = (c : ℤ) • n := by
      simp [F]
    rw [← e2, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hX v.1 v.2]
  have h4 : ∀ (φ : (Fin r → ℤ) →+ ℤ) n, (c : ℤ) * φ n = ∑ v ∈ s, X v n * φ v := by
    intro φ n
    have := congrArg φ (h1 n)
    rw [map_zsmul, map_sum, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun v _ => by rw [map_zsmul, smul_eq_mul]
  have huniq : ∀ (a b : (Fin r → ℤ) → ℤ), ∑ v ∈ s, a v • v = ∑ v ∈ s, b v • v → ∀ v ∈ s, a v = b v := by
    intro a b hab v hv
    have h0 : ∑ v : s, (a v - b v) • (v : Fin r → ℤ) = 0 := by
      rw [Finset.sum_coe_sort s (fun v => (a v - b v) • v)]
      simp only [sub_smul, Finset.sum_sub_distrib, hab, sub_self]
    have := Fintype.linearIndependent_iff.1 hli (fun v : s => a v - b v) h0 ⟨v, hv⟩
    simpa [sub_eq_zero] using this
  have h2 : ∀ v ∈ s, ∀ w ∈ s, X v w = if v = w then (c : ℤ) else 0 := by
    intro v hv w hw
    have e : ∑ u ∈ s, X u w • u = ∑ u ∈ s, (if u = w then (c : ℤ) else 0) • u := by
      rw [← h1 w]
      simp [Finset.sum_ite_eq', hw, ite_smul]
    exact huniq _ _ e v hv
  have h3 : ∀ n, ∑ v ∈ s, X v n = ℓ n := by
    intro n
    have e := h4 ℓ n
    have e' : ∑ v ∈ s, X v n * ℓ v = (c : ℤ) * ∑ v ∈ s, X v n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [hht v hv, mul_comm]
    rw [e'] at e
    exact (mul_left_cancel₀ hc0 e).symm
  refine ⟨X, h1, h2, h3, h4, ?_, ?_⟩
  · intro n hn v hv
    have hns := mem_span_of_maximal_of_dvd h hV hs hmax n hn
    rw [← hrange] at hns
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hns
    have e : ∑ u ∈ s, X u n • u =
        ∑ u ∈ s, (if hu : u ∈ s then (c : ℤ) * k ⟨u, hu⟩ else 0) • u := by
      rw [← h1 n, ← hk, Finset.smul_sum, ← Finset.sum_attach s, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dif_pos u.2, mul_smul]
    rw [huniq _ _ e v hv, dif_pos hv]
    exact Dvd.intro _ rfl
  · intro n
    constructor
    · rintro ⟨a, ha, hn⟩ v hv
      have e := map_eq_sum_mul_of_toQ_eq_sum (X v) s a n hn
      have e' : ∑ w ∈ s, a w * ((X v w : ℤ) : ℚ) = a v * c := by
        rw [Finset.sum_eq_single v]
        · rw [h2 v hv v hv, if_pos rfl]; simp
        · intro w hw hwv
          rw [h2 v hv w hw, if_neg (Ne.symm hwv)]; simp
        · intro hv'; exact absurd hv hv'
      rw [e'] at e
      have : (0 : ℚ) ≤ (X v n : ℚ) := by rw [e]; exact mul_nonneg (ha v) (by positivity)
      exact_mod_cast this
    · intro hpos
      refine ⟨fun v => if v ∈ s then (X v n : ℚ) / c else 0, fun v => ?_, ?_⟩
      · by_cases hv : v ∈ s
        · simp only [if_pos hv]
          exact div_nonneg (by exact_mod_cast hpos v hv) (by positivity)
        · simp [hv]
      · have e := congrArg toRatVec (h1 n)
        have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
        funext i
        have ei := congrFun e i
        simp only [toRatVec, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at ei ⊢
        push_cast at ei
        rw [Finset.sum_congr rfl (g := fun v => ((X v n : ℚ) * (v i : ℚ)) / c) (fun v hv => by
          rw [if_pos hv]; ring), ← Finset.sum_div, ← ei]
        field_simp

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
