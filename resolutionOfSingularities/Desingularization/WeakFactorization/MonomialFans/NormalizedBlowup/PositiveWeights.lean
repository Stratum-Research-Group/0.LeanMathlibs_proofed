import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.NormalFan
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem supportedIn_of_mem_vertexMonoid (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (hΓ : ∀ γ ∈ Γ, SupportedIn S γ)
    (hg : SupportedIn S g) : ∀ c ∈ vertexMonoid S Γ g, SupportedIn S c := by
  rintro c ⟨n, hn, hc⟩
  let P : AddSubmonoid (Fin m → ℤ) :=
    { carrier := {x | SupportedIn S x}
      zero_mem' := fun i _ => rfl
      add_mem' := by
        intro a b ha hb i hi
        simp [ha i hi, hb i hi] }
  have hle : AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ))) ≤ P := by
    rw [AddSubmonoid.closure_le]
    rintro x (hx | ⟨γ, hγ, rfl⟩)
    · simp only [unitVectors, Finset.coe_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      intro i hi
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [Pi.single_apply, this]
    · intro i hi
      simp [hΓ γ hγ i hi, hg i hi]
  intro i hi
  have := hle hc i hi
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem exists_clear_denominators {k : ℕ} (c : Fin k → ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ j, ∃ z : ℤ, (D : ℚ) * c j = z := by
  classical
  refine ⟨∏ j, (c j).den, Finset.prod_pos fun j _ => (c j).den_pos, fun j => ?_⟩
  refine ⟨(∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ)) * (c j).num, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (c i).den) (Finset.mem_univ j)]
  push_cast
  rw [mul_comm ((c j).den : ℚ), mul_assoc, mul_comm ((c j).den : ℚ), Rat.mul_den_eq_num]

theorem exists_positive_weight_of_isPointedAt (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (hΓ : ∀ γ ∈ Γ, SupportedIn S γ)
    (hg : g ∈ Γ) (hp : IsPointedAt S Γ g) : ∃ w : Fin m → ℤ, (∀ i ∈ S, 0 < w i) ∧ (∀ i, i ∉ S → w i = 0) ∧
      ∀ c ∈ vertexMonoid S Γ g, c ≠ 0 → 0 < intPairing c w := by
  classical
  set gens : Finset (Fin m → ℤ) := (unitVectors S ∪ Γ.image (fun γ => γ - g)).filter (fun x => x ≠ 0) with hgens
  set k := gens.card
  let e : Fin k ≃ gens := gens.equivFin.symm
  let a : Fin k → Fin m → ℤ := fun j => (e j).1
  have ha_mem : ∀ j, a j ∈ gens := fun j => (e j).2
  have hcl : ∀ j, a j ∈ AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ))) := by
    intro j
    have h := Finset.mem_filter.mp (ha_mem j)
    apply AddSubmonoid.subset_closure
    rcases Finset.mem_union.mp h.1 with h1 | h1
    · exact Or.inl h1
    · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h1
      exact Or.inr ⟨γ, hγ, he⟩
  have hane : ∀ j, a j ≠ 0 := fun j => (Finset.mem_filter.mp (ha_mem j)).2
  let φ : Fin k → (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ := fun j =>
    { toFun := fun x => ∑ l, (a j l : ℚ) * x (Fin.castSucc l) - x (Fin.last m)
      map_add' := by intro x y; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring }
  let uu : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => - x (Fin.last m)
      map_add' := by intro x y; simp only [Pi.add_apply]; ring
      map_smul' := by intro c x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hex : ∃ x : Fin (m + 1) → ℚ, (∀ j, 0 ≤ φ j x) ∧ 0 < x (Fin.last m) := by
    by_contra hno
    push Not at hno
    obtain ⟨c, hc0, hc⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma (m + 1) k φ uu (fun x hx => by
      show 0 ≤ - x (Fin.last m)
      linarith [hno x hx])
    have hev : ∀ x, uu x = ∑ j, c j * φ j x := by
      intro x
      rw [hc, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, smul_eq_mul]
    have hsum1 : ∑ j, c j = 1 := by
      have := hev (Pi.single (Fin.last m) 1)
      have e1 : uu (Pi.single (Fin.last m) 1) = -1 := by simp [uu]
      have e2 : ∀ j, φ j (Pi.single (Fin.last m) 1) = -1 := by
        intro j
        show ∑ l, (a j l : ℚ) * (Pi.single (Fin.last m) (1 : ℚ) : Fin (m + 1) → ℚ) (Fin.castSucc l) -
          (Pi.single (Fin.last m) (1 : ℚ) : Fin (m + 1) → ℚ) (Fin.last m) = -1
        have : ∀ l : Fin m, (Pi.single (Fin.last m) (1 : ℚ) : Fin (m + 1) → ℚ) (Fin.castSucc l) = 0 := by
          intro l; rw [Pi.single_apply, if_neg (Fin.castSucc_lt_last l).ne]
        simp [this]
      rw [e1] at this
      simp only [e2, mul_neg, mul_one, Finset.sum_neg_distrib] at this
      linarith
    have hsum0 : ∀ l, ∑ j, c j * (a j l : ℚ) = 0 := by
      intro l
      have := hev (Pi.single (Fin.castSucc l) 1)
      have e1 : uu (Pi.single (Fin.castSucc l) 1) = 0 := by
        show -(Pi.single (Fin.castSucc l) (1 : ℚ) : Fin (m + 1) → ℚ) (Fin.last m) = 0
        rw [Pi.single_apply, if_neg (Fin.castSucc_lt_last l).ne']; simp
      have e2 : ∀ j, φ j (Pi.single (Fin.castSucc l) 1) = (a j l : ℚ) := by
        intro j
        show ∑ l', (a j l' : ℚ) * (Pi.single (Fin.castSucc l) (1 : ℚ) : Fin (m + 1) → ℚ) (Fin.castSucc l') -
          (Pi.single (Fin.castSucc l) (1 : ℚ) : Fin (m + 1) → ℚ) (Fin.last m) = a j l
        rw [Pi.single_apply (Fin.castSucc l) (1 : ℚ) (Fin.last m), if_neg (Fin.castSucc_lt_last l).ne', sub_zero]
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'
          rw [Pi.single_apply, if_neg (fun h => hl' (Fin.castSucc_injective m h))]; simp
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [e1] at this
      simp only [e2] at this
      linarith
    obtain ⟨D, hD, hz⟩ := exists_clear_denominators c
    choose z hz using hz
    have hz0 : ∀ j, 0 ≤ z j := fun j => by
      have : (0 : ℚ) ≤ z j := by rw [← hz j]; exact mul_nonneg (by positivity) (hc0 j)
      exact_mod_cast this
    obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < c j := by
      by_contra hc'
      push Not at hc'
      have : ∑ j, c j ≤ 0 := Finset.sum_nonpos fun j _ => hc' j
      linarith
    have hzj₀ : 0 < z j₀ := by
      have : (0 : ℚ) < z j₀ := by rw [← hz j₀]; exact mul_pos (by exact_mod_cast hD) hj₀
      exact_mod_cast this
    have hzero : ∑ j, z j • a j = 0 := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have : ((∑ j, z j * a j l : ℤ) : ℚ) = 0 := by
        push_cast
        rw [Finset.sum_congr rfl fun j _ => by rw [← hz j], ← Finset.sum_congr rfl fun j _ => (mul_assoc (D : ℚ) (c j) (a j l : ℚ)).symm,
          ← Finset.mul_sum, hsum0 l, mul_zero]
      exact_mod_cast this
    set cl := AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ)))
    have hmem : ∀ j, (z j).toNat • a j ∈ cl := fun j => AddSubmonoid.nsmul_mem _ (hcl j) _
    have hzz : ∀ j, (z j).toNat • a j = z j • a j := by
      intro j; funext l
      simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Int.toNat_of_nonneg (hz0 j)]
    have hy : (z j₀).toNat • a j₀ ∈ vertexMonoid S Γ g := ⟨1, one_pos, by rw [one_smul]; exact hmem j₀⟩
    have hny : -((z j₀).toNat • a j₀) ∈ vertexMonoid S Γ g := by
      refine ⟨1, one_pos, ?_⟩
      rw [one_smul]
      have : -((z j₀).toNat • a j₀) = ∑ j ∈ Finset.univ.erase j₀, (z j).toNat • a j := by
        have h2 := Finset.add_sum_erase Finset.univ (fun j => z j • a j) (Finset.mem_univ j₀)
        rw [hzero] at h2
        rw [Finset.sum_congr rfl fun j _ => hzz j, hzz j₀]
        rw [neg_eq_iff_add_eq_zero]; exact h2
      rw [this]
      exact AddSubmonoid.sum_mem _ fun j _ => hmem j
    have h0 := hp _ hy hny
    rw [hzz j₀] at h0
    have := smul_eq_zero.mp h0
    rcases this with h | h
    · exact absurd h hzj₀.ne'
    · exact hane j₀ h
  obtain ⟨x, hxφ, hxt⟩ := hex
  obtain ⟨D, hD, hz⟩ := exists_clear_denominators (fun l : Fin m => x (Fin.castSucc l))
  choose w1 hw1 using hz
  have hpos : ∀ j, 0 < intPairing (a j) w1 := by
    intro j
    have h1 := hxφ j
    have : (0 : ℚ) < (intPairing (a j) w1 : ℚ) := by
      have e : (intPairing (a j) w1 : ℚ) = D * ∑ l, (a j l : ℚ) * x (Fin.castSucc l) := by
        unfold intPairing; push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [← hw1 l]; ring
      rw [e]
      have h1' : x (Fin.last m) ≤ ∑ l, (a j l : ℚ) * x (Fin.castSucc l) := by
        have : 0 ≤ ∑ l, (a j l : ℚ) * x (Fin.castSucc l) - x (Fin.last m) := h1
        linarith
      exact mul_pos (by exact_mod_cast hD) (lt_of_lt_of_le hxt h1')
    exact_mod_cast this
  have hgen : ∀ y ∈ (unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ)), y = 0 ∨ 0 < intPairing y w1 := by
    intro y hy
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    right
    have hyg : y ∈ gens := by
      refine Finset.mem_filter.mpr ⟨?_, hy0⟩
      rcases hy with hy | ⟨γ, hγ, rfl⟩
      · exact Finset.mem_union_left _ hy
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hγ)
    obtain ⟨j, hj⟩ : ∃ j, a j = y := ⟨e.symm ⟨y, hyg⟩, by simp [a]⟩
    rw [← hj]; exact hpos j
  have hcl2 : ∀ y ∈ AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ))),
      y = 0 ∨ 0 < intPairing y w1 := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy => exact hgen y hy
    | zero => exact Or.inl rfl
    | add y y' _ _ h1 h2 =>
      rcases h1 with h1 | h1
      · rw [h1, zero_add]; exact h2
      rcases h2 with h2 | h2
      · rw [h2, add_zero]; exact Or.inr h1
      right
      rw [intPairing_comm, intPairing_add_right, intPairing_comm w1, intPairing_comm w1]
      omega
  have hsuppg : SupportedIn S g := hΓ g hg
  have hMs := supportedIn_of_mem_vertexMonoid S Γ g hΓ hsuppg
  have hmain : ∀ c ∈ vertexMonoid S Γ g, c ≠ 0 → 0 < intPairing c w1 := by
    rintro c ⟨n, hn, hc⟩ hc0
    rcases hcl2 _ hc with h | h
    · exfalso
      apply hc0
      funext i
      have := congrFun h i
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at this
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (by exact_mod_cast h') hn.ne'
      · exact h'
    · have e : intPairing (n • c) w1 = n * intPairing c w1 := by
        unfold intPairing; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by simp [Pi.smul_apply, nsmul_eq_mul]; ring
      rw [e] at h
      exact pos_of_mul_pos_right h (by positivity)
  let w : Fin m → ℤ := fun i => if i ∈ S then w1 i else 0
  have hdw : ∀ c, SupportedIn S c → intPairing c w = intPairing c w1 := by
    intro c hc
    unfold intPairing
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ S
    · simp [w, hl]
    · simp [w, hl, hc l hl]
  refine ⟨w, fun i hi => ?_, fun i hi => by simp [w, hi], fun c hc hc0 => ?_⟩
  · have hM := single_mem_vertexMonoid S Γ g hi
    have hne : (Pi.single i 1 : Fin m → ℤ) ≠ 0 := by
      intro h; have := congrFun h i; simp at this
    have := hmain _ hM hne
    rw [← hdw _ (hMs _ hM)] at this
    have e : intPairing (Pi.single i 1) w = w i := by
      unfold intPairing; rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rwa [e] at this
  · rw [hdw c (hMs c hc)]
    exact hmain c hc hc0

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
