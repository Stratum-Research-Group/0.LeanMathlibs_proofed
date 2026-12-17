import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.CaratheodoryRepresentation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.MeetCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ProjectiveAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Exchange
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exchange_increases_value (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    (hU : ∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p)
    {D : Finset (Submonoid M)} (hD : ∀ G, G ∈ D ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤) {N : ℕ} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.thresholdExponent b D ≤ N)
    {u : M →* Multiplicative ℕ} {t : Submonoid M → ℚ} (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t) {G G' : Submonoid M}
    (hG : G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t) (hG' : G' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t) (hinc : ¬ G ≤ G') (hinc' : ¬ G' ≤ G) :
    ∃ t', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t' := by
  classical
  have hGD : G ∈ D := (Finset.mem_filter.1 hG).1
  have hG'D : G' ∈ D := (Finset.mem_filter.1 hG').1
  have hGp : 0 < t G := (Finset.mem_filter.1 hG).2
  have hG'p : 0 < t G' := (Finset.mem_filter.1 hG').2
  have hGG' : G ≠ G' := fun h => hinc (h ▸ le_rfl)
  set p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b (b G * b G') with hp_def
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b (b G * b G') p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition_of_exists (hU _).exists
  have hH : G ⊓ G' ∈ p.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.inf_mem_decomposition hM hb ((hD G).1 hGD) ((hD G').1 hG'D) hd
  have hc : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_coeff_pos hd hH
  have hHG : G ⊓ G' < G := lt_of_le_of_ne inf_le_left (fun h => hinc (by rw [← h]; exact inf_le_right))
  have hHG' : G ⊓ G' < G' := lt_of_le_of_ne inf_le_right (fun h => hinc' (by rw [← h]; exact inf_le_left))
  have hlab : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (G ⊓ G') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hd.1.1 _ hH).1 (hd.1.1 _ hH).2 hHG
  have hlab' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G' < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (G ⊓ G') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hd.1.1 _ hH).1 (hd.1.1 _ hH).2 hHG'
  have hNc : 2 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G' * N := by
    have h1 : (⌈2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G'⌉₊ + 1 : ℕ) ≤ N := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient_bound_le_thresholdExponent hGD hG'D).trans hN
    have h2 : (2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G') ≤ ⌈2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G'⌉₊ := Nat.le_ceil _
    have h3 : ((⌈2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G'⌉₊ + 1 : ℕ) : ℚ) ≤ N := by exact_mod_cast h1
    push_cast at h3
    have h4 : 2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G' < N := by linarith
    rw [div_lt_iff₀ hc] at h4
    linarith [mul_comm (N : ℚ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G')]
  have hgap := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pow_add_pow_lt_mul_pow hc hNc hlab hlab'
  have hbeta : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G' * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (G ⊓ G') ≤ ∑ K ∈ p.1, p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K := by
    have := Finset.single_le_sum (f := fun K => p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K)
      (fun K hK => mul_nonneg (hd.2.1.2 _) (pow_nonneg (Nat.cast_nonneg _) _)) hH
    exact this
  set ε := min (t G) (t G') with hε
  have hεpos : 0 < ε := lt_min hGp hG'p
  have hpD : p.1 ⊆ D := fun K hK => (hD K).2 (hd.1.1 K hK)
  set t' : Submonoid M → ℚ := fun K => t K + ε * ((if K ∈ p.1 then p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) else 0) -
    (if K = G then 1 else 0) - (if K = G' then 1 else 0)) with ht'_def
  have hsum : ∀ f : Submonoid M → ℚ, ∑ K ∈ D, t' K * f K =
      ∑ K ∈ D, t K * f K + ε * (∑ K ∈ p.1, p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) * f K - f G - f G') := by
    intro f
    have e1 : ∑ K ∈ D, (if K ∈ p.1 then p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) else 0) * f K = ∑ K ∈ p.1, p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) * f K := by
      simp only [ite_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hpD]
    have e2 : ∀ G₀ ∈ D, ∑ K ∈ D, (if K = G₀ then (1 : ℚ) else 0) * f K = f G₀ := by
      intro G₀ hG₀; simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' D G₀ f, if_pos hG₀]
    have : ∀ K, t' K * f K = t K * f K + ε * ((if K ∈ p.1 then p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) else 0) * f K) -
        ε * ((if K = G then (1 : ℚ) else 0) * f K) - ε * ((if K = G' then (1 : ℚ) else 0) * f K) :=
      fun K => by simp only [t']; ring
    rw [Finset.sum_congr rfl (fun K _ => this K), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2 G hGD, e2 G' hG'D]
    ring
  refine ⟨t', ⟨fun K => ?_, fun K hK => ?_, fun m => ?_⟩, ?_⟩
  · have hy : 0 ≤ (if K ∈ p.1 then p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) else 0) := by
      split_ifs
      · exact hd.2.1.2 _
      · exact le_rfl
    have h1 : ε ≤ t G := min_le_left _ _
    have h2 : ε ≤ t G' := min_le_right _ _
    simp only [t']
    by_cases k1 : K = G
    · subst k1
      rw [if_pos rfl, if_neg hGG']
      nlinarith
    · by_cases k2 : K = G'
      · subst k2
        rw [if_neg k1, if_pos rfl]
        nlinarith
      · rw [if_neg k1, if_neg k2]
        nlinarith [ht.1 K]
  · have k1 : K ≠ G := fun h => hK (h ▸ hGD)
    have k2 : K ≠ G' := fun h => hK (h ▸ hG'D)
    have k3 : K ∉ p.1 := fun h => hK (hpD h)
    simp only [t', if_neg k1, if_neg k2, if_neg k3, ht.2.1 K hK]; ring
  · rw [hsum (fun K => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b K) m : ℚ)), ← ht.2.2 m]
    have e := hd.2.2.2 m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hM b hd.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom', Nat.cast_add] at e
    have : ∑ K ∈ p.1, p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b K) m : ℚ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G') m := by
      rw [e]; exact Finset.sum_congr rfl fun K _ => mul_comm _ _
    rw [this]; ring
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue
    rw [hsum (fun K => (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K)]
    have : 0 < ∑ K ∈ p.1, p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K - (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G - (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G' := by linarith
    have := mul_pos hεpos this
    linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Exchange
