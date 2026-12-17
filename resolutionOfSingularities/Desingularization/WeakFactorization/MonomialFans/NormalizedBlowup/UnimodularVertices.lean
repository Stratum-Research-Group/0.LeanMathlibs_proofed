import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.NewtonData
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.WeakFactorization

variable {m : ℕ}

def toRat (v : Fin m → ℤ) : Fin m → ℚ := fun i => (v i : ℚ)

theorem pairing_add (c : Fin m → ℤ) (w w' : Fin m → ℚ) : pairing c (w + w') = pairing c w + pairing c w' := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_sub (c : Fin m → ℤ) (w w' : Fin m → ℚ) : pairing c (w - w') = pairing c w - pairing c w' := by
  simp only [pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pairing_smul (c : Fin m → ℤ) (a : ℚ) (w : Fin m → ℚ) : pairing c (a • w) = a * pairing c w := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem pairing_add_left (c d : Fin m → ℤ) (w : Fin m → ℚ) : pairing (c + d) w = pairing c w + pairing d w := by
  simp only [pairing, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem pairing_sub_left (c d : Fin m → ℤ) (w : Fin m → ℚ) : pairing (c - d) w = pairing c w - pairing d w := by
  simp only [pairing, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem pairing_neg_left (c : Fin m → ℤ) (w : Fin m → ℚ) : pairing (-c) w = - pairing c w := by
  simp only [pairing, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem pairing_nsmul_left (n : ℕ) (c : Fin m → ℤ) (w : Fin m → ℚ) : pairing (n • c) w = n * pairing c w := by
  simp only [pairing, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]

theorem pairing_toRat (c v : Fin m → ℤ) : pairing c (toRat v) = (intPairing c v : ℚ) := by
  unfold pairing intPairing toRat
  push_cast
  rfl

theorem pairing_sum {ι : Type*} (c : Fin m → ℤ) (s : Finset ι) (f : ι → Fin m → ℚ) :
    pairing c (∑ i ∈ s, f i) = ∑ i ∈ s, pairing c (f i) := by
  simp only [pairing, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem pairing_single (i : Fin m) (w : Fin m → ℚ) : pairing (Pi.single i 1) w = w i := by
  simp [pairing, Pi.single_apply]

theorem intPairing_comm (c v : Fin m → ℤ) : intPairing c v = intPairing v c := by
  simp only [intPairing, mul_comm]

theorem intPairing_add_right (c v v' : Fin m → ℤ) : intPairing c (v + v') = intPairing c v + intPairing c v' := by
  simp only [intPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem intPairing_sub_right (c v v' : Fin m → ℤ) : intPairing c (v - v') = intPairing c v - intPairing c v' := by
  simp only [intPairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem intPairing_smul_right (c v : Fin m → ℤ) (a : ℤ) : intPairing c (a • v) = a * intPairing c v := by
  simp only [intPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem intPairing_sum_right {ι : Type*} (c : Fin m → ℤ) (s : Finset ι) (f : ι → Fin m → ℤ) :
    intPairing c (∑ i ∈ s, f i) = ∑ i ∈ s, intPairing c (f i) := by
  simp only [intPairing, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem eq_zero_of_intPairing_self {w : Fin m → ℤ} (h : intPairing w w = 0) : w = 0 := by
  funext l
  have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))).1 h l (Finset.mem_univ _)
  simpa using mul_self_eq_zero.1 hl

theorem supportFunction_le {Γ : Finset (Fin m → ℤ)} {γ : Fin m → ℤ} (hγ : γ ∈ Γ) (w : Fin m → ℚ) : supportFunction Γ w ≤ pairing γ w := by
  unfold supportFunction
  rw [dif_pos ⟨γ, hγ⟩]
  exact Finset.inf'_le _ hγ

theorem exists_supportFunction_eq {Γ : Finset (Fin m → ℤ)} (hne : Γ.Nonempty) (w : Fin m → ℚ) : ∃ γ ∈ Γ, supportFunction Γ w = pairing γ w := by
  unfold supportFunction
  rw [dif_pos hne]
  obtain ⟨γ, hγ, h⟩ := Finset.exists_mem_eq_inf' hne (fun g => pairing g w)
  exact ⟨γ, hγ, h⟩

theorem supportFunction_eq_of {Γ : Finset (Fin m → ℤ)} {g : Fin m → ℤ} (hg : g ∈ Γ) {w : Fin m → ℚ}
    (h : ∀ γ ∈ Γ, pairing g w ≤ pairing γ w) : supportFunction Γ w = pairing g w := by
  refine le_antisymm (supportFunction_le hg w) ?_
  unfold supportFunction
  rw [dif_pos ⟨g, hg⟩]
  exact Finset.le_inf' _ _ h

theorem pairing_eq_supportFunction_iff {Γ : Finset (Fin m → ℤ)} {g : Fin m → ℤ} (hg : g ∈ Γ) (w : Fin m → ℚ) :
    pairing g w = supportFunction Γ w ↔ ∀ γ ∈ Γ, pairing g w ≤ pairing γ w := by
  constructor
  · intro h γ hγ
    rw [h]
    exact supportFunction_le hγ w
  · intro h
    exact (supportFunction_eq_of hg h).symm

section
variable {S : Finset (Fin m)} {Γ : Finset (Fin m → ℤ)} {g : Fin m → ℤ} {r u : Fin m → Fin m → ℤ}

theorem IsUnimodularVertex.ray_injective (hF : IsUnimodularVertex S Γ g r u) {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (h : r i = r j) : i = j := by
  by_contra hne
  have h1 := hF.dual_pairing i hi j hj
  rw [if_neg hne, ← h, hF.dual_pairing i hi i hi, if_pos rfl] at h1
  exact one_ne_zero h1

theorem IsUnimodularVertex.intPairing_dualRay_ray_self (hF : IsUnimodularVertex S Γ g r u) {i : Fin m} (hi : i ∈ S) : intPairing (u i) (r i) = 1 := by
  simpa using hF.dual_pairing i hi i hi

theorem IsUnimodularVertex.eq_sum_intPairing_smul (hF : IsUnimodularVertex S Γ g r u) (y : Fin m → ℤ) (hy : SupportedIn S y) :
    y = ∑ i ∈ S, intPairing (u i) y • r i := by
  set z := y - ∑ i ∈ S, intPairing (u i) y • r i with hz
  have hzS : SupportedIn S z := fun l hl => by
    simp only [hz, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy l hl, Finset.sum_eq_zero (fun i hi => by rw [hF.ray_supportedIn i hi l hl, mul_zero]), sub_zero]
  have hu : ∀ j ∈ S, intPairing (u j) z = 0 := by
    intro j hj
    rw [hz, intPairing_sub_right, intPairing_sum_right]
    simp_rw [intPairing_smul_right]
    rw [Finset.sum_eq_single j]
    · rw [hF.dual_pairing j hj j hj, if_pos rfl, mul_one, sub_self]
    · intro i hi hij
      rw [hF.dual_pairing j hj i hi, if_neg (Ne.symm hij), mul_zero]
    · intro h
      exact absurd hj h
  have e := hF.expand z hzS
  have hzz : intPairing z z = 0 := by
    calc intPairing z z = intPairing z (∑ i ∈ S, intPairing z (r i) • u i) := by rw [← e]
      _ = ∑ i ∈ S, intPairing z (r i) * intPairing z (u i) := by
        rw [intPairing_sum_right]
        simp_rw [intPairing_smul_right]
      _ = 0 := Finset.sum_eq_zero fun i hi => by rw [intPairing_comm z (u i), hu i hi, mul_zero]
  exact sub_eq_zero.1 (eq_zero_of_intPairing_self hzz)

theorem IsUnimodularVertex.sum_dualRay_mul_ray (hF : IsUnimodularVertex S Γ g r u) {l : Fin m} (hl : l ∈ S) (k : Fin m) :
    ∑ i ∈ S, u i l * r i k = if l = k then 1 else 0 := by
  have hy : SupportedIn S (Pi.single l (1 : ℤ)) := fun i hi => by
    rw [Pi.single_apply, if_neg (fun (h : i = l) => hi (h ▸ hl))]
  have e := congrFun (hF.eq_sum_intPairing_smul _ hy) k
  have hp : ∀ i, intPairing (u i) (Pi.single l 1) = u i l := by
    intro i
    simp [intPairing, Pi.single_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp] at e
  rw [← e, Pi.single_apply]
  by_cases h : l = k
  · subst h
    simp
  · rw [if_neg (Ne.symm h), if_neg h]

theorem IsUnimodularVertex.eq_sum_pairing_smul_rat (hF : IsUnimodularVertex S Γ g r u) (w : Fin m → ℚ) (hw : ∀ l, l ∉ S → w l = 0) :
    w = ∑ i ∈ S, pairing (u i) w • toRat (r i) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pairing, toRat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ l, ∑ i ∈ S, (u i l : ℚ) * w l * (r i k : ℚ) = w l * ((if l = k then 1 else 0 : ℤ) : ℚ) := by
    intro l
    by_cases hl : l ∈ S
    · rw [← hF.sum_dualRay_mul_ray hl k]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [hw l hl]
      simp
  simp_rw [key]
  simp

theorem IsUnimodularVertex.pairing_dualRay_ray (hF : IsUnimodularVertex S Γ g r u) {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) :
    pairing (u i) (toRat (r j)) = if i = j then 1 else 0 := by
  rw [pairing_toRat, hF.dual_pairing i hi j hj]
  split_ifs <;> simp

private theorem cone_toRat_mem {τ : Finset (Fin m → ℤ)} {v : Fin m → ℤ} (hv : v ∈ τ) :
    toRat v ∈ rationalCone τ := by
  refine ⟨fun x => if x = v then 1 else 0, fun x => by
    show (0 : ℚ) ≤ if x = v then 1 else 0
    split_ifs <;> norm_num, ?_⟩
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos hv]
  rfl

private theorem cone_add_mem {τ : Finset (Fin m → ℤ)} {x y : Fin m → ℚ} (hx : x ∈ rationalCone τ)
    (hy : y ∈ rationalCone τ) : x + y ∈ rationalCone τ := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨fun v => a v + b v, fun v => add_nonneg (ha v) (hb v), by simp only [add_smul, Finset.sum_add_distrib]⟩

private theorem cone_smul_mem {τ : Finset (Fin m → ℤ)} {q : ℚ} (hq : 0 ≤ q) {x : Fin m → ℚ}
    (hx : x ∈ rationalCone τ) : q • x ∈ rationalCone τ := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun v => q * a v, fun v => mul_nonneg hq (ha v), by simp only [Finset.smul_sum, mul_smul]⟩

private theorem cone_zero_mem (τ : Finset (Fin m → ℤ)) : (0 : Fin m → ℚ) ∈ rationalCone τ :=
  ⟨fun _ => 0, fun _ => le_refl _, by simp⟩

theorem IsUnimodularVertex.mem_cone_iff (hF : IsUnimodularVertex S Γ g r u) (τ : Finset (Fin m → ℤ)) (hτ : τ ⊆ S.image r)
    (x : Fin m → ℚ) : x ∈ rationalCone τ ↔ (∀ l, l ∉ S → x l = 0) ∧
      ∀ i ∈ S, 0 ≤ pairing (u i) x ∧ (r i ∉ τ → pairing (u i) x = 0) := by
  have hval : ∀ i ∈ S, ∀ v ∈ τ, pairing (u i) (toRat v) = if v = r i then 1 else 0 := by
    intro i hi v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hτ hv)
    rw [hF.pairing_dualRay_ray hi hj]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg (fun h => hij (hF.ray_injective hj hi h).symm)]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun l hl => ?_, fun i hi => ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hτ hv)
      simp [hF.ray_supportedIn j hj l hl]
    · have hp : pairing (u i) (∑ v ∈ τ, c v • fun l => ((v l : ℤ) : ℚ)) = if r i ∈ τ then c (r i) else 0 := by
        rw [pairing_sum]
        have hterm : ∀ v ∈ τ, pairing (u i) (c v • fun l => ((v l : ℤ) : ℚ)) = c v * (if v = r i then 1 else 0) :=
          fun v hv => by
            rw [pairing_smul]
            exact congrArg (c v * ·) (hval i hi v hv)
        rw [Finset.sum_congr rfl hterm]
        simp
      rw [hp]
      refine ⟨by split_ifs; exacts [hc _, le_refl _], fun h => if_neg h⟩
  · rintro ⟨hw, hpos⟩
    rw [hF.eq_sum_pairing_smul_rat x hw]
    refine Finset.sum_induction _ (· ∈ rationalCone τ) (fun a b ha hb => cone_add_mem ha hb) (cone_zero_mem τ) ?_
    intro i hi
    by_cases h : r i ∈ τ
    · exact cone_smul_mem (hpos i hi).1 (cone_toRat_mem h)
    · rw [(hpos i hi).2 h, zero_smul]
      exact cone_zero_mem τ

theorem IsUnimodularVertex.mem_cone_rays_iff (hF : IsUnimodularVertex S Γ g r u) (hΓ : ∀ γ ∈ Γ, SupportedIn S γ) (hg : SupportedIn S g)
    (w : Fin m → ℚ) : w ∈ rationalCone (S.image r) ↔
      (∀ l, 0 ≤ w l) ∧ (∀ l, l ∉ S → w l = 0) ∧ ∀ γ ∈ Γ, pairing g w ≤ pairing γ w := by
  rw [hF.mem_cone_iff (S.image r) (subset_refl _)]
  constructor
  · rintro ⟨hw, hpos⟩
    have hexp := hF.eq_sum_pairing_smul_rat w hw
    refine ⟨fun l => ?_, hw, fun γ hγ => ?_⟩
    · rw [hexp, Finset.sum_apply]
      refine Finset.sum_nonneg fun i hi => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hpos i hi).1 (show (0 : ℚ) ≤ ((r i l : ℤ) : ℚ) by exact_mod_cast (ray_supportedIn_and_nonneg S Γ g r u hF i hi).2 l)
    · have hsup : SupportedIn S (γ - g) := fun l hl => by
        rw [Pi.sub_apply, hΓ γ hγ l hl, hg l hl, sub_zero]
      have hmem := (hF.mem_vertexMonoid_iff (γ - g) hsup).1 (sub_mem_vertexMonoid S Γ g hγ)
      rw [← sub_nonneg, ← pairing_sub_left, hexp, pairing_sum]
      refine Finset.sum_nonneg fun i hi => ?_
      rw [pairing_smul, pairing_toRat]
      exact mul_nonneg (hpos i hi).1 (by exact_mod_cast hmem i hi)
  · rintro ⟨hnn, hw, hΓw⟩
    refine ⟨hw, fun i hi => ⟨?_, fun h => absurd (Finset.mem_image_of_mem r hi) h⟩⟩
    let P : AddSubmonoid (Fin m → ℤ) :=
      { carrier := {c | 0 ≤ pairing c w}
        add_mem' := fun {a b} ha hb => by
          change 0 ≤ pairing a w at ha
          change 0 ≤ pairing b w at hb
          change 0 ≤ pairing (a + b) w
          rw [pairing_add_left]
          exact add_nonneg ha hb
        zero_mem' := by simp [pairing] }
    have hui : u i ∈ vertexMonoid S Γ g :=
      (hF.mem_vertexMonoid_iff (u i) (hF.dualRay_supportedIn i hi)).2 fun j hj => by
        rw [hF.dual_pairing i hi j hj]
        split_ifs <;> norm_num
    show u i ∈ P
    refine vertexMonoid_subset_of S Γ g P ?_ ?_ ?_ (u i) hui
    · intro c n hn hc
      change 0 ≤ pairing (n • c) w at hc
      change 0 ≤ pairing c w
      rw [pairing_nsmul_left] at hc
      rcases lt_or_ge (pairing c w) 0 with hneg | hnonneg
      · have hlt : (n : ℚ) * pairing c w < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hneg
        linarith
      · exact hnonneg
    · intro l _
      change 0 ≤ pairing _ w
      rw [pairing_single]
      exact hnn l
    · intro γ hγ
      change 0 ≤ pairing _ w
      rw [pairing_sub_left]
      linarith [hΓw γ hγ]

end

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
