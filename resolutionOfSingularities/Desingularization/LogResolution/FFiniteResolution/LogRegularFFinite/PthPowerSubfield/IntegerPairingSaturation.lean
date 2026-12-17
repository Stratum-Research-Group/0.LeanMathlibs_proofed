import Desingularization.CommutativeAlgebra.FarkasWeyl
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.SaturatedMonoidPairing

open scoped BigOperators

def intDot {r : ℕ} (s x : Fin r → ℤ) : ℤ := ∑ l, s l * x l

def ratPairing {r : ℕ} (x : Fin r → ℤ) : (Fin r → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ l, v l * (x l : ℚ)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

theorem ratPairing_apply {r : ℕ} (x : Fin r → ℤ) (v : Fin r → ℚ) : ratPairing x v = ∑ l, v l * (x l : ℚ) := rfl

theorem ratPairing_intCast {r : ℕ} (x s : Fin r → ℤ) : ratPairing x (fun l => (s l : ℚ)) = ((intDot s x : ℤ) : ℚ) := by
  simp [ratPairing_apply, intDot]

theorem intDot_add {r : ℕ} (s x y : Fin r → ℤ) : intDot s (x + y) = intDot s x + intDot s y := by
  simp [intDot, mul_add, Finset.sum_add_distrib]

theorem intDot_nsmul {r : ℕ} (s x : Fin r → ℤ) (q : ℕ) : intDot s (q • x) = q * intDot s x := by
  simp [intDot, Finset.mul_sum, mul_left_comm]

theorem intDot_nonneg_of_mem {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {T : Set (Fin r → ℤ)}
    (hT : AddSubmonoid.closure T = Q) {s : Fin r → ℤ} (hs : ∀ g ∈ T, 0 ≤ intDot s g) {x : Fin r → ℤ}
    (hx : x ∈ Q) : 0 ≤ intDot s x := by
  rw [← hT] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem g hg => exact hs g hg
  | zero => simp [intDot]
  | add x y _ _ hx hy => rw [intDot_add]; exact add_nonneg hx hy

theorem mem_of_intDot_nonneg_of_saturated {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) {m : ℕ} (g : Fin m → (Fin r → ℤ)) (hg : ∀ j, g j ∈ Q)
    (S : Finset (Fin r → ℤ))
    (hW : ∀ v : Fin r → ℚ, (∀ j, 0 ≤ ratPairing (g j) v) →
      ∃ c : (Fin r → ℤ) → ℚ, (∀ s, 0 ≤ c s) ∧ v = ∑ s ∈ S, c s • (fun l => (s l : ℚ)))
    (x : Fin r → ℤ) (hx : ∀ s ∈ S, 0 ≤ intDot s x) : x ∈ Q := by
  classical
  obtain ⟨c, hc0, hc⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma r m (fun j => ratPairing (g j)) (ratPairing x) (fun v hv => by
    obtain ⟨c, hc0, hv'⟩ := hW v hv
    rw [hv', map_sum]
    refine Finset.sum_nonneg fun s hs => ?_
    rw [map_smul, smul_eq_mul, ratPairing_intCast]
    exact mul_nonneg (hc0 s) (by exact_mod_cast hx s hs))
  have hcoord : ∀ l, (x l : ℚ) = ∑ j, c j * (g j l : ℚ) := by
    intro l
    have h := LinearMap.congr_fun hc (Pi.single l 1)
    simpa [ratPairing_apply, Pi.single_apply, LinearMap.sum_apply, Finset.sum_apply] using h
  have hnat : ∀ j, ∃ n : ℕ, ((∏ i, (c i).den : ℕ) : ℚ) * c j = n := by
    intro j
    have hprod : (∏ i, (c i).den : ℕ) = (c j).den * ∏ i ∈ Finset.univ.erase j, (c i).den :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hz : ((∏ i, (c i).den : ℕ) : ℚ) * c j = (((c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ) : ℤ) : ℚ) := by
      rw [hprod]; push_cast
      rw [← Rat.mul_den_eq_num]; ring
    have hnn : (0 : ℚ) ≤ ((∏ i, (c i).den : ℕ) : ℚ) * c j := mul_nonneg (Nat.cast_nonneg _) (hc0 j)
    rw [hz] at hnn ⊢
    refine ⟨((c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ)).toNat, ?_⟩
    have h0 : (0 : ℤ) ≤ (c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ) := by exact_mod_cast hnn
    rw [← Int.toNat_of_nonneg h0]; push_cast; rfl
  choose n hn using hnat
  have hD : 0 < ∏ i, (c i).den := Finset.prod_pos fun i _ => (c i).den_pos
  apply hsat x _ hD
  have hx' : (∏ i, (c i).den) • x = ∑ j, n j • g j := by
    funext l
    apply Int.cast_injective (α := ℚ)
    simp only [Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [hcoord l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hn j]
    simp [Pi.mul_apply]
  rw [hx']
  exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (hg j) _

theorem exists_bound_mem_of_nsmul_add_mem {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hfg : Q.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) (a : Fin r → ℤ) :
    ∃ N : ℕ, ∀ q : ℕ, N < q → ∀ b, q • b + a ∈ Q → b ∈ Q := by
  classical
  obtain ⟨T, hT, -⟩ := hfg.exists_minimal_closure_eq
  let g : Fin T.card → (Fin r → ℤ) := fun j => (T.equivFin.symm j).1
  have hgT : ∀ j, g j ∈ T := fun j => (T.equivFin.symm j).2
  have hTg : ∀ t ∈ T, ∃ j, g j = t := fun t ht => ⟨T.equivFin ⟨t, ht⟩, by simp [g]⟩
  obtain ⟨S, hS1, hS2⟩ := Desingularization.CommutativeAlgebraAndCones.RationalCones.weylTheorem r T.card (fun j => ratPairing (g j))
  have hDotNonneg : ∀ s ∈ S, ∀ y ∈ Q, 0 ≤ intDot s y := fun s hs y hy =>
    intDot_nonneg_of_mem hT (fun t ht => by
      obtain ⟨j, rfl⟩ := hTg t (by exact_mod_cast ht)
      have h := hS1 s hs j
      rw [ratPairing_intCast] at h
      exact_mod_cast h) hy
  refine ⟨∑ s ∈ S, (intDot s a).toNat, fun q hq b hb => ?_⟩
  refine mem_of_intDot_nonneg_of_saturated Q hsat g (fun j => hT ▸ AddSubmonoid.subset_closure (by exact_mod_cast hgT j)) S
    (fun v hv => (hS2 v).1 hv) b fun s hs => ?_
  have h1 := hDotNonneg s hs _ hb
  rw [intDot_add, intDot_nsmul] at h1
  have hsum : (intDot s a).toNat ≤ ∑ s ∈ S, (intDot s a).toNat :=
    Finset.single_le_sum (f := fun s => (intDot s a).toNat) (fun _ _ => Nat.zero_le _) hs
  have hle : intDot s a ≤ ((∑ s ∈ S, (intDot s a).toNat : ℕ) : ℤ) :=
    (Int.self_le_toNat _).trans (by exact_mod_cast hsum)
  have hq' : ((∑ s ∈ S, (intDot s a).toNat : ℕ) : ℤ) < q := by exact_mod_cast hq
  by_contra hneg
  push Not at hneg
  have : intDot s b ≤ -1 := by omega
  nlinarith

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.SaturatedMonoidPairing
