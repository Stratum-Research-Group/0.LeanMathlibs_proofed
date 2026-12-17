import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.ProfileExchange
import Desingularization.WeakFactorization.Fans.MultiplicityExchange
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.PrimitiveCentre
import Desingularization.WeakFactorization.Fans.StarSubdivisionExistence
import Desingularization.WeakFactorization.Fans.MaximalConesOfStar
import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.StarProfileOfFace
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

private theorem toRatVec_sum_aux {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin k → ℤ) :
    toRatVec (∑ i ∈ s, f i) = ∑ i ∈ s, toRatVec (f i) := by
  funext j
  simp [toRatVec, Finset.sum_apply]

private theorem neg_part_sum_ne_zero {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S)
    {θ : Finset (Fin (m + 1) → ℤ)} (hθS : θ ∈ S.cones) {r : (Fin (m + 1) → ℤ) → ℚ}
    {j : Fin (m + 1) → ℤ} (hj : j ∈ θ) (hjr : r j < 0) :
    ∑ u ∈ θ.filter (fun u => r u < 0), primitivePart (projInt u) ≠ 0 := by
  intro hsum
  have hpi : ∀ u ∈ θ, projInt u ≠ 0 := fun u hu => projInt_ne_zero_of_convex hc hθS hu
  obtain ⟨c, hcdef⟩ : ∃ c : (Fin (m + 1) → ℤ) → ℚ,
      c = fun u => if r u < 0 then (projScale u)⁻¹ else 0 := ⟨_, rfl⟩
  have hx : (∑ u ∈ θ, c u • toRatVec u) ∈ rationalCone θ := by
    refine ⟨c, fun u => ?_, rfl⟩
    rw [hcdef]
    dsimp only
    split_ifs
    · exact inv_nonneg.mpr (show (0:ℚ) ≤ ((Finset.univ.gcd (projInt u) : ℤ) : ℚ) by exact_mod_cast gcd_nonneg _)
    · exact le_refl 0
  have hpx : projRat (∑ u ∈ θ, c u • toRatVec u) = 0 := by
    rw [projRat_sum_smul]
    have hterm : ∀ u ∈ θ, c u • projRat (toRatVec u) = if r u < 0 then projPrimitive u else 0 := by
      intro u hu
      rw [projRat_eq_projScale_smul, smul_smul, hcdef]
      dsimp only
      split_ifs
      · rw [inv_mul_cancel₀ (projScale_pos (hpi u hu)).ne', one_smul]
      · rw [zero_mul, zero_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    simp only [projPrimitive]
    rw [← toRatVec_sum_aux, hsum]
    funext i
    simp [toRatVec]
  have h0 := (hc θ hθS _ hx _ hx (by rw [hpx, neg_zero])).1
  have hcj := coeff_eq_zero_of_sum_eq_zero (S.linearIndependent θ hθS) h0 j hj
  rw [hcdef] at hcj
  dsimp only at hcj
  rw [if_pos hjr] at hcj
  exact inv_ne_zero (projScale_pos (hpi j hj)).ne' hcj

theorem exists_star_data {S : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {θ : Finset (Fin (m + 1) → ℤ)} (hθS : θ ∈ S.cones)
    (hθ : IsProjectedCircuit θ) (h3 : 2 < θ.card) :
    ∃ (S' : SimplicialFan (m + 1)) (v : Fin (m + 1) → ℤ) (r : (Fin (m + 1) → ℤ) → ℚ) (e : ℚ),
      IsStarSubdivision S' S θ v ∧ IsProjectedRelation θ r ∧ (∀ u ∉ θ, r u = 0) ∧ (∀ j ∈ θ, |r j| ≤ 1) ∧ HasGoodNegativePart θ r ∧ 1 ≤ e ∧
      projInt v ≠ 0 ∧ e • projPrimitive v = ∑ z ∈ θ.filter (fun z => r z < 0), projPrimitive z := by
  have hpi : ∀ u ∈ θ, projInt u ≠ 0 := fun u hu => projInt_ne_zero_of_convex hc hθS hu
  obtain ⟨r0, hr0, hr0z⟩ := exists_relation hθ.1 hpi
  have hr0ne : ∀ u ∈ θ, r0 u ≠ 0 := relation_ne_zero_of_circuit hθ hr0
  have hne : θ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image θ (fun u => |r0 u|) hne
  have hMpos : 0 < |r0 j0| := abs_pos.mpr (hr0ne j0 hj0)
  have scale : ∀ c : ℚ, c ≠ 0 → IsProjectedRelation θ (fun u => c * r0 u) := by
    intro c hc0
    refine ⟨⟨j0, hj0, mul_ne_zero hc0 (hr0ne j0 hj0)⟩, ?_⟩
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hr0.2, smul_zero]
  have hb1 : ∀ j ∈ θ, |(fun u => |r0 j0|⁻¹ * r0 u) j| ≤ 1 := by
    intro j hj
    dsimp only
    rw [abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ hMpos, mul_one]
    exact hmax j hj
  have hex : ∃ j ∈ θ, |(fun u => |r0 j0|⁻¹ * r0 u) j| = 1 := by
    refine ⟨j0, hj0, ?_⟩
    dsimp only
    rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ hMpos.ne']
  have hcard : 3 ≤ {j ∈ θ | (fun u => |r0 j0|⁻¹ * r0 u) j ≠ 0}.card := by
    rw [Finset.filter_true_of_mem (fun x hx => mul_ne_zero (inv_ne_zero hMpos.ne') (hr0ne x hx))]
    omega
  obtain ⟨c, hc0, hb, hgood⟩ : ∃ c : ℚ, c ≠ 0 ∧ (∀ j ∈ θ, |c * r0 j| ≤ 1) ∧
      HasGoodNegativePart θ (fun u => c * r0 u) := by
    rcases hasGoodNegativePart_or_neg θ _ hb1 hex hcard with h | h
    · exact ⟨|r0 j0|⁻¹, inv_ne_zero hMpos.ne', hb1, h⟩
    · refine ⟨-|r0 j0|⁻¹, neg_ne_zero.mpr (inv_ne_zero hMpos.ne'), fun j hj => ?_, ?_⟩
      · rw [neg_mul, abs_neg]
        exact hb1 j hj
      · simpa only [neg_mul] using h
  have hr := scale c hc0
  have hrz : ∀ u ∉ θ, c * r0 u = 0 := fun u hu => by rw [hr0z u hu, mul_zero]
  have hrne : ∀ u ∈ θ, c * r0 u ≠ 0 := fun u hu => mul_ne_zero hc0 (hr0ne u hu)
  obtain ⟨jn, hjn, hjneg⟩ := hgood.1
  have hnz := neg_part_sum_ne_zero (r := fun u => c * r0 u) hc hθS hjn (by simp only at hjneg; linarith)
  obtain ⟨v, hvprim, hvrel, e, he, heq⟩ :=
    exists_primitive_centre (S.linearIndependent θ hθS) hpi hr.2 hb hrne hnz
  obtain ⟨S', hS'⟩ := starSubdivision_exists (m + 1) S θ v hθS hne hvprim hvrel
  have hprv : projInt v ≠ 0 := by
    intro h0
    apply hnz
    have h1 : toRatVec (∑ u ∈ θ.filter (fun u => c * r0 u < 0), primitivePart (projInt u)) = 0 := by
      rw [heq, h0]
      funext i
      simp [toRatVec, primitivePart]
    funext i
    have hi := congrFun h1 i
    simp only [toRatVec, Finset.sum_apply, Pi.zero_apply] at hi ⊢
    exact_mod_cast hi
  refine ⟨S', v, fun u => c * r0 u, e, ⟨hθS, hne, hvprim, hvrel, hS'⟩, hr, hrz, hb, hgood, he, hprv, ?_⟩
  simp only [projPrimitive]
  rw [← toRatVec_sum_aux, ← heq]

theorem profile_star_le (hX : MultiplicityExchangeFormula) {S S' : SimplicialFan (m + 1)} (hc : HasStronglyConvexProjection S) {θ : Finset (Fin (m + 1) → ℤ)}
    (hθ : IsProjectedCircuit θ) (h3 : 2 < θ.card) {v : Fin (m + 1) → ℤ} {r : (Fin (m + 1) → ℤ) → ℚ} {e : ℚ}
    (hst : IsStarSubdivision S' S θ v) (hr : IsProjectedRelation θ r) (hr0 : ∀ u ∉ θ, r u = 0) (hr1 : ∀ j ∈ θ, |r j| ≤ 1)
    (hneg : HasGoodNegativePart θ r) (he : 1 ≤ e) (hprv : projInt v ≠ 0)
    (hcen : e • projPrimitive v = ∑ z ∈ θ.filter (fun z => r z < 0), projPrimitive z)
    {κ : Finset (Fin (m + 1) → ℤ)} (hκ : κ ∈ S.cones) (hθκ : θ ⊆ κ) {u : Fin (m + 1) → ℤ} (hu : u ∈ θ) :
    coneInvariant (insert v (κ.erase u)) ≤ coneInvariant κ ∧
    (coneInvariant (insert v (κ.erase u)) = coneInvariant κ →
      r u = -1 ∧ (∀ j ∈ κ, r j = -1 → j = u) ∧ ∀ j ∈ κ.erase u, 0 ≤ exchangeCoeff r e u j) := by
  exact profile_star_le_of_face hX hc hθ h3 hst hr hr0 hr1 hneg he hprv hcen hκ hθκ hu

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
