import Desingularization.WeakFactorization.Fans.GoodCentres
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem exists_circuit_subset_of_not_independent {η : Finset (Fin (m + 1) → ℤ)} (h : ¬ ProjectionIndependent η) : ∃ θ ⊆ η, IsProjectedCircuit θ := by
  classical
  obtain ⟨θ, hθ, hmin⟩ := Finset.exists_min_image
    (η.powerset.filter (fun θ => ¬ ProjectionIndependent θ)) Finset.card
    ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self η, h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hθ
  refine ⟨θ, hθ.1, hθ.2, fun θ' hθ' => ?_⟩
  by_contra hn
  have hle := hmin θ' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hθ'.subset.trans hθ.1), hn⟩)
  exact absurd (Finset.card_lt_card hθ') (not_lt.mpr hle)

theorem projRat_sum {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ s, f i) = ∑ i ∈ s, projRat (f i) := by
  funext j
  simp only [projRat, Finset.sum_apply]

theorem projRat_smul_eq (c : ℚ) (x : Fin (m + 1) → ℚ) : projRat (c • x) = c • projRat x := by
  funext j
  simp only [projRat, Pi.smul_apply]

theorem eq_smul_vertical_of_projRat_eq_zero {x : Fin (m + 1) → ℚ} (h : projRat x = 0) : x = heightCoord x • vertical := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [heightCoord, vertical]
  | cast j =>
    have hj := congrFun h j
    simp only [projRat, Pi.zero_apply] at hj
    simp [vertical, hj, Fin.castSucc_ne_last]

theorem ne_zero_of_isPrimitive {k : ℕ} {u : Fin k → ℤ} (h : IsPrimitive u) : u ≠ 0 := by
  intro hu
  unfold IsPrimitive at h
  have h0 : (Finset.univ : Finset (Fin k)).gcd (0 : Fin k → ℤ) = 0 := Finset.gcd_eq_zero_iff.mpr (fun _ _ => rfl)
  rw [hu, h0] at h
  exact zero_ne_one h

theorem projInt_ne_zero_of_mem_cone {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ η) : projInt u ≠ 0 := by
  intro h0
  have hproj : projRat (toRatVec u) = 0 := by
    funext i
    have hi := congrFun h0 i
    simp only [projInt, Pi.zero_apply] at hi
    simp [projRat, toRatVec, hi]
  have hmem : toRatVec u ∈ rationalCone η := by
    refine ⟨fun v => if v = u then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', if_pos hu]
    rfl
  obtain ⟨hx, -⟩ := hc η hη _ hmem _ hmem (by rw [hproj, neg_zero])
  have hu0 : u = 0 := by
    funext i
    have hi := congrFun hx i
    simpa [toRatVec] using hi
  exact ne_zero_of_isPrimitive (S.isPrimitive η hη u hu) hu0

private lemma exists_relation_of_not_independent {θ : Finset (Fin (m + 1) → ℤ)} (h : ¬ ProjectionIndependent θ) :
    ∃ t : (Fin (m + 1) → ℤ) → ℚ, (∀ v ∉ θ, t v = 0) ∧ (∃ v ∈ θ, t v ≠ 0) ∧
      ∑ v ∈ θ, t v • projRat (toRatVec v) = 0 := by
  classical
  unfold ProjectionIndependent at h
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi⟩ := h
  refine ⟨fun v => if hv : v ∈ θ then g ⟨v, hv⟩ else 0, fun v hv => dif_neg hv, ⟨i.1, i.2, ?_⟩, ?_⟩
  · dsimp only
    rw [dif_pos (Finset.mem_coe.mp i.2)]
    exact hi
  · rw [← hg, ← Finset.sum_finset_coe]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only
    rw [dif_pos (Finset.mem_coe.mp i.2)]

private lemma eq_zero_of_sum_eq_zero_of_cone {S : SimplicialFan (m + 1)} {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    (a : (Fin (m + 1) → ℤ) → ℚ) (ha : ∑ u ∈ η, a u • toRatVec u = 0) : ∀ u ∈ η, a u = 0 := by
  have hli := S.linearIndependent η hη
  rw [Fintype.linearIndependent_iff] at hli
  intro u hu
  refine hli (fun v => a v) ?_ ⟨u, hu⟩
  rw [← ha]
  exact Finset.sum_finset_coe (fun v => a v • toRatVec v) η

private lemma primitivePart_projInt_eq_smul {u : Fin (m + 1) → ℤ} (hu : projInt u ≠ 0) :
    ∃ g : ℚ, g ≠ 0 ∧ toRatVec (primitivePart (projInt u)) = g • projRat (toRatVec u) := by
  have hG : (Finset.univ.gcd (projInt u) : ℤ) ≠ 0 := by
    intro hG
    exact hu (funext fun i => Finset.gcd_eq_zero_iff.mp hG i (Finset.mem_univ i))
  have hGq : ((Finset.univ.gcd (projInt u) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hG
  refine ⟨((Finset.univ.gcd (projInt u) : ℤ) : ℚ)⁻¹, inv_ne_zero hGq, ?_⟩
  funext i
  simp only [toRatVec, primitivePart, projRat, Pi.smul_apply, smul_eq_mul]
  rw [Int.cast_div (Finset.gcd_dvd (Finset.mem_univ i)) hGq, div_eq_inv_mul]
  rfl

theorem relation_eq_zero_off_dependent {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {η θ : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    (hθ : θ ⊆ η) (hdep : ¬ ProjectionIndependent θ) {r : (Fin (m + 1) → ℤ) → ℚ}
    (hr : ∑ u ∈ η, r u • toRatVec (primitivePart (projInt u)) = 0) : ∀ u ∈ η, u ∉ θ → r u = 0 := by
  classical
  have hg : ∀ u ∈ η, ∃ g : ℚ, g ≠ 0 ∧ toRatVec (primitivePart (projInt u)) = g • projRat (toRatVec u) :=
    fun u hu => primitivePart_projInt_eq_smul (projInt_ne_zero_of_mem_cone hc hη hu)
  choose! g hg0 hgeq using hg
  have hs : projRat (∑ u ∈ η, (r u * g u) • toRatVec u) = 0 := by
    rw [projRat_sum, ← hr]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [projRat_smul_eq, hgeq u hu, smul_smul]
  obtain ⟨t, ht0, ⟨v, hvθ, hv⟩, ht⟩ := exists_relation_of_not_independent hdep
  have ht' : projRat (∑ u ∈ η, t u • toRatVec u) = 0 := by
    rw [projRat_sum, ← ht]
    refine (Finset.sum_subset hθ (fun u _ hu => ?_)).symm.trans (Finset.sum_congr rfl (fun u _ => ?_))
    · rw [projRat_smul_eq, ht0 u hu, zero_smul]
    · rw [projRat_smul_eq]
  have es := eq_smul_vertical_of_projRat_eq_zero hs
  have et := eq_smul_vertical_of_projRat_eq_zero ht'
  generalize heightCoord (∑ u ∈ η, (r u * g u) • toRatVec u) = a at es
  generalize heightCoord (∑ u ∈ η, t u • toRatVec u) = b at et
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul] at et
    exact hv (eq_zero_of_sum_eq_zero_of_cone hη t et v (hθ hvθ))
  have key : ∑ u ∈ η, (b * (r u * g u) - a * t u) • toRatVec u = 0 := by
    have hsplit : ∑ u ∈ η, (b * (r u * g u) - a * t u) • toRatVec u =
        b • ∑ u ∈ η, (r u * g u) • toRatVec u - a • ∑ u ∈ η, t u • toRatVec u := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [sub_smul, mul_smul]
    rw [hsplit, es, et, smul_smul, smul_smul, mul_comm, sub_self]
  intro u hu huθ
  have hz := eq_zero_of_sum_eq_zero_of_cone hη _ key u hu
  simp only [ht0 u huθ, mul_zero, sub_zero] at hz
  have hrg : r u * g u = 0 := (mul_eq_zero.mp hz).resolve_left hb
  exact (mul_eq_zero.mp hrg).resolve_right (hg0 u hu)

private lemma projectionIndependent_mono {θ γ : Finset (Fin (m + 1) → ℤ)} (h : θ ⊆ γ)
    (hγ : ProjectionIndependent γ) : ProjectionIndependent θ := by
  have hs : (θ : Set (Fin (m + 1) → ℤ)) ⊆ (γ : Set (Fin (m + 1) → ℤ)) := Finset.coe_subset.mpr h
  exact hγ.comp (Set.inclusion hs) (Set.inclusion_injective hs)

theorem isCodefinite_of_small_dependent {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {η θ γ : Finset (Fin (m + 1) → ℤ)}
    (hη : η ∈ S.cones) (hθ : θ ⊆ η) (hdep : ¬ ProjectionIndependent θ) (hcard : θ.card ≤ 2) (hγ : γ ⊆ η) (hi : ProjectionIndependent γ) :
    IsCodefinite η γ := by
  classical
  refine ⟨hγ, hi, fun r hr => ?_⟩
  rintro ⟨⟨u, hu, hpos⟩, ⟨u', hu', hneg⟩⟩
  have hoff := relation_eq_zero_off_dependent hc hη hθ hdep hr.2
  have huθ : u ∈ θ := by
    by_contra h
    exact (ne_of_gt hpos) (hoff u (hγ hu) h)
  have hu'θ : u' ∈ θ := by
    by_contra h
    exact (ne_of_lt hneg) (hoff u' (hγ hu') h)
  have hne : u ≠ u' := by
    rintro rfl
    exact absurd (hpos.trans hneg) (lt_irrefl _)
  have hpair : ({u, u'} : Finset (Fin (m + 1) → ℤ)) ⊆ θ := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact huθ
    · exact hu'θ
  have heq : ({u, u'} : Finset (Fin (m + 1) → ℤ)) = θ :=
    Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hne]; exact hcard)
  have hθγ : θ ⊆ γ := by
    rw [← heq]
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hu'
  exact hdep (projectionIndependent_mono hθγ hi)

end Desingularization.WeakFactorization.Fans
