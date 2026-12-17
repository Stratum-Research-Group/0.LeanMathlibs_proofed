import Desingularization.WeakFactorization.Fans.PiecewiseLinearExtension
import Desingularization.WeakFactorization.Fans.CobordismSlice.PrimitiveImage
import Desingularization.WeakFactorization.Fans.IsIsolatedWall.Setting
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.CircuitRelations
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem nonneg_combination_mem_cone {d : ℕ} {s : Finset (Fin d → ℤ)} (c : (Fin d → ℤ) → ℚ) (hc : ∀ v ∈ s, 0 ≤ c v) :
    ∑ v ∈ s, c v • toRatVec v ∈ rationalCone s := by
  refine ⟨fun v => if v ∈ s then c v else 0, fun v => ?_, ?_⟩
  · by_cases hv : v ∈ s
    · dsimp only
      rw [if_pos hv]
      exact hc v hv
    · dsimp only
      rw [if_neg hv]
  · exact Finset.sum_congr rfl (fun v hv => by dsimp only; rw [if_pos hv]; rfl)

theorem not_nonneg_combination_eq_smul_vertical {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hcob : IsToricCobordism S Δ Δ')
    {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones)
    (c : (Fin (m + 1) → ℤ) → ℚ) (hc0 : ∀ v ∈ σ, 0 ≤ c v) {t : ℚ} (ht : t ≠ 0)
    (h : ∑ v ∈ σ, c v • toRatVec v = t • vertical) : False := by
  have hx : ∑ v ∈ σ, c v • toRatVec v ∈ rationalCone σ := nonneg_combination_mem_cone c hc0
  have h0 : (0 : Fin (m + 1) → ℚ) ∈ rationalCone σ := by
    simpa using nonneg_combination_mem_cone (s := σ) (fun _ => (0 : ℚ)) (fun _ _ => le_refl 0)
  have hp : projRat (∑ v ∈ σ, c v • toRatVec v) = -projRat 0 := by
    rw [h]
    funext i
    simp [projRat, vertical, Pi.single_apply, (Fin.castSucc_lt_last i).ne]
  have hzero := (hcob.1 σ hσ _ hx _ h0 hp).1
  rw [h] at hzero
  have hlast := congrFun hzero (Fin.last m)
  simp [vertical, ht] at hlast

theorem coeff_pos_and_neg_nonempty {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hcob : IsToricCobordism S Δ Δ') {σ : Finset (Fin (m + 1) → ℤ)}
    (hσ : σ ∈ S.cones) {β : (Fin (m + 1) → ℤ) → ℚ} (hrel : vertical = ∑ u ∈ σ, β u • toRatVec u) :
    (σ.filter (fun u => 0 < β u)).Nonempty ∧ (σ.filter (fun u => β u < 0)).Nonempty := by
  constructor
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    refine not_nonneg_combination_eq_smul_vertical hcob hσ (fun u => -β u)
      (fun u hu => neg_nonneg.2 (not_lt.1 (hne hu))) (t := -1) (by norm_num) ?_
    rw [hrel]
    simp [neg_smul, Finset.sum_neg_distrib]
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    refine not_nonneg_combination_eq_smul_vertical hcob hσ β
      (fun u hu => not_lt.1 (hne hu)) (t := 1) one_ne_zero ?_
    rw [hrel, one_smul]

theorem independent_filter {S : SimplicialFan (m + 1)} {σ : Finset (Fin (m + 1) → ℤ)} (hc : IsFanCircuit S σ)
    (p : (Fin (m + 1) → ℤ) → Prop) [DecidablePred p] (h : ∃ u ∈ σ, ¬ p u) : ProjectionIndependent (σ.filter p) := by
  apply hc.2.2
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  obtain ⟨u, hu, hpu⟩ := h
  rw [← heq] at hu
  exact hpu (Finset.mem_filter.1 hu).2

noncomputable def rationalExtension (f : (Fin m → ℤ) →ₗ[ℤ] ℤ) : (Fin m → ℚ) →ₗ[ℚ] ℚ where
  toFun y := ∑ j, ((f (fun k => if j = k then 1 else 0) : ℤ) : ℚ) * y j
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

theorem rationalExtension_cast (f : (Fin m → ℤ) →ₗ[ℤ] ℤ) (z : Fin m → ℤ) : rationalExtension f (toRatVec z) = (f z : ℚ) := by
  have h1 : f z = ∑ j, z j * f (fun k => if j = k then 1 else 0) := by
    conv_lhs => rw [pi_eq_sum_univ z]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [rationalExtension, LinearMap.coe_mk, AddHom.coe_mk, toRatVec]
  rw [h1]
  push_cast
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem primitiveProjection_injOn {τ : Finset (Fin (m + 1) → ℤ)} (hτ : ProjectionIndependent τ)
    {w v : Fin (m + 1) → ℤ} (hw : w ∈ τ) (hv : v ∈ τ)
    (h : CobordismSlice.primitiveProjection w = CobordismSlice.primitiveProjection v) : w = v := by
  by_contra hwv
  have hdec : ∀ x : Fin (m + 1) → ℤ,
      projInt x = (Finset.univ.gcd (projInt x)) • CobordismSlice.primitiveProjection x := by
    intro x
    funext j
    simp only [CobordismSlice.primitiveProjection, primitivePart, Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ j))).symm
  have hli : LinearIndependent ℚ
      (fun x : ((τ : Set (Fin (m + 1) → ℤ))) => projRat (toRatVec (x : Fin (m + 1) → ℤ))) := hτ
  have hproj : ∀ x : Fin (m + 1) → ℤ, projRat (toRatVec x) = toRatVec (projInt x) := fun _ => rfl
  have hnz := hli.ne_zero ⟨w, hw⟩
  have hne' : (⟨v, hv⟩ : ((τ : Set (Fin (m + 1) → ℤ)))) ≠ ⟨w, hw⟩ :=
    fun e => hwv (congrArg Subtype.val e).symm
  rw [linearIndependent_iff'] at hli
  obtain ⟨gw, hgw⟩ : ∃ g : ℤ, projInt w = g • CobordismSlice.primitiveProjection w := ⟨_, hdec w⟩
  obtain ⟨gv, hgv⟩ : ∃ g : ℤ, projInt v = g • CobordismSlice.primitiveProjection v := ⟨_, hdec v⟩
  have hc := hli {⟨w, hw⟩, ⟨v, hv⟩}
    (fun x => if x = ⟨w, hw⟩ then (gv : ℚ) else -(gw : ℚ)) ?_ ⟨v, hv⟩ (by simp)
  · rw [if_neg hne', neg_eq_zero, Int.cast_eq_zero] at hc
    apply hnz
    simp only
    rw [hproj, hgw, hc, zero_smul]
    funext j
    simp [toRatVec]
  · rw [Finset.sum_pair hne'.symm, if_pos rfl, if_neg hne']
    simp only
    rw [hproj, hproj, hgw, hgv, h]
    funext j
    simp [toRatVec]
    ring

theorem exists_int_coeff_eq_mul {S : SimplicialFan (m + 1)} (hn : ProjectionNonsingular S) {σ : Finset (Fin (m + 1) → ℤ)} (hc : IsFanCircuit S σ)
    {γ : (Fin (m + 1) → ℤ) → ℚ} (hrel : ∑ w ∈ σ, γ w • toRatVec (CobordismSlice.primitiveProjection w) = 0)
    {u v : Fin (m + 1) → ℤ} (hu : u ∈ σ) (hv : v ∈ σ) (huv : u ≠ v) : ∃ k : ℤ, γ v = k * γ u := by
  have hτc : σ.erase u ∈ S.cones := S.2 σ hc.1 (σ.erase u) (Finset.erase_subset u σ)
  have hτi : ProjectionIndependent (σ.erase u) := hc.2.2 (σ.erase u) (Finset.erase_ssubset hu)
  obtain ⟨b, hb⟩ := hn (σ.erase u) hτc hτi
  have hvτ : v ∈ σ.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have hpp : ∀ w ∈ σ.erase u, ∃ j, b j = CobordismSlice.primitiveProjection w := by
    intro w hw
    have hmem : CobordismSlice.primitiveProjection w ∈ (projImage (σ.erase u) : Set (Fin m → ℤ)) := by
      simp only [projImage, Finset.coe_image]
      exact ⟨w, hw, rfl⟩
    exact hb hmem
  obtain ⟨i, hi⟩ := hpp v hvτ
  have key := congrArg (rationalExtension (b.coord i)) hrel
  rw [map_sum, map_zero] at key
  simp only [map_smul, rationalExtension_cast, smul_eq_mul] at key
  rw [← Finset.add_sum_erase σ _ hu] at key
  have hrest : ∑ w ∈ σ.erase u,
      γ w * ((b.coord i (CobordismSlice.primitiveProjection w) : ℤ) : ℚ) = γ v := by
    rw [Finset.sum_eq_single v]
    · rw [← hi, Module.Basis.coord_apply, Module.Basis.repr_self]
      simp
    · intro w hw hwv
      obtain ⟨j, hj⟩ := hpp w hw
      have hji : j ≠ i := by
        intro e
        apply hwv
        apply primitiveProjection_injOn hτi hw hvτ
        rw [← hj, ← hi, e]
      rw [← hj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg hji]
      simp
    · intro h
      exact absurd hvτ h
  rw [hrest] at key
  refine ⟨-(b.coord i (CobordismSlice.primitiveProjection u)), ?_⟩
  push_cast
  linear_combination key

theorem coeff_eq_or_eq_neg {S : SimplicialFan (m + 1)} (hn : ProjectionNonsingular S) {σ : Finset (Fin (m + 1) → ℤ)} (hc : IsFanCircuit S σ)
    {γ : (Fin (m + 1) → ℤ) → ℚ} (hrel : ∑ w ∈ σ, γ w • toRatVec (CobordismSlice.primitiveProjection w) = 0) (hne : ∀ w ∈ σ, γ w ≠ 0)
    {u v : Fin (m + 1) → ℤ} (hu : u ∈ σ) (hv : v ∈ σ) : γ v = γ u ∨ γ v = - γ u := by
  by_cases huv : u = v
  · left
    rw [huv]
  obtain ⟨k, hk⟩ := exists_int_coeff_eq_mul hn hc hrel hu hv huv
  obtain ⟨k', hk'⟩ := exists_int_coeff_eq_mul hn hc hrel hv hu (Ne.symm huv)
  have hvne := hne v hv
  have h1 : γ v = ((k * k' : ℤ) : ℚ) * γ v := by
    calc γ v = k * γ u := hk
      _ = k * (k' * γ v) := by rw [← hk']
      _ = ((k * k' : ℤ) : ℚ) * γ v := by push_cast; ring
  have hq : ((k * k' : ℤ) : ℚ) = 1 := mul_right_cancel₀ hvne (h1.symm.trans (one_mul _).symm)
  have hkk : k * k' = 1 := by exact_mod_cast hq
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkk with h | h
  · left
    rw [hk, h]
    simp
  · right
    rw [hk, h]
    simp

end Desingularization.WeakFactorization.CircuitRelations
