import Desingularization.WeakFactorization.CircuitRelations.Coefficients
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.CircuitRelations
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

private lemma cs_projRat_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ s, f i) = ∑ i ∈ s, projRat (f i) := by
  funext j
  simp [projRat, Finset.sum_apply]

private lemma cs_projRat_smul {m : ℕ} (a : ℚ) (x : Fin (m + 1) → ℚ) :
    projRat (a • x) = a • projRat x := by
  funext j
  simp [projRat]

private lemma cs_projRat_vertical {m : ℕ} : projRat (vertical : Fin (m + 1) → ℚ) = 0 := by
  funext j
  simp [projRat, vertical, Pi.single_apply, (Fin.castSucc_lt_last j).ne]

private lemma cs_eq_smul_vertical {m : ℕ} (w : Fin (m + 1) → ℚ) (h : projRat w = 0) :
    w = w (Fin.last m) • vertical := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [vertical]
  | cast j =>
    have hj := congrFun h j
    simp only [projRat, Pi.zero_apply] at hj
    simp [vertical, Pi.single_apply, (Fin.castSucc_lt_last j).ne, hj]

private lemma cs_projRat_toRatVec {m : ℕ} (u : Fin (m + 1) → ℤ) :
    projRat (toRatVec u) =
      CobordismSlice.projectionContent u • toRatVec (CobordismSlice.primitiveProjection u) := by
  funext j
  unfold projRat toRatVec CobordismSlice.projectionContent CobordismSlice.primitiveProjection primitivePart projInt
  simp only [Pi.smul_apply, smul_eq_mul]
  obtain ⟨k, hk⟩ : (Finset.univ.gcd fun i => u (Fin.castSucc i)) ∣ u j.castSucc :=
    Finset.gcd_dvd (Finset.mem_univ j)
  by_cases hg : (Finset.univ.gcd fun i => u (Fin.castSucc i)) = 0
  · rw [hk, hg]; simp
  · rw [hk, Int.mul_ediv_cancel_left _ hg]; push_cast; ring

private lemma cs_content_nonneg {m : ℕ} (u : Fin (m + 1) → ℤ) :
    0 ≤ CobordismSlice.projectionContent u := by
  unfold CobordismSlice.projectionContent
  exact_mod_cast Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

private lemma cs_toRatVec_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℤ) :
    toRatVec (∑ i ∈ s, f i) = ∑ i ∈ s, toRatVec (f i) := by
  funext j
  simp [toRatVec, Finset.sum_apply]

private lemma cs_toRatVec_injective {d : ℕ} : Function.Injective (toRatVec : (Fin d → ℤ) → Fin d → ℚ) := by
  intro x y h
  funext j
  have hj := congrFun h j
  simp only [toRatVec] at hj
  exact_mod_cast hj

theorem circuit_split : CircuitSplits := by
  intro m Δ Δ' S σ hcob hn hc
  obtain ⟨hσ, hdep, hmin⟩ := id hc
  
  have hdep' : ¬ LinearIndepOn ℚ (fun v => projRat (toRatVec v)) (σ : Set (Fin (m + 1) → ℤ)) := hdep
  rw [linearIndepOn_finset_iff] at hdep'
  push Not at hdep'
  obtain ⟨g, hg, u₀, hu₀, hgu₀⟩ := hdep'
  obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1) → ℚ, w = ∑ u ∈ σ, g u • toRatVec u := ⟨_, rfl⟩
  have hpw : projRat w = 0 := by
    rw [hw, cs_projRat_sum]
    simpa [cs_projRat_smul] using hg
  have hindS : LinearIndepOn ℚ (fun v => toRatVec v) (σ : Set (Fin (m + 1) → ℤ)) := S.3 σ hσ
  have ht : w (Fin.last m) ≠ 0 := by
    intro h0
    have hw0 : ∑ u ∈ σ, g u • toRatVec u = 0 := by
      rw [← hw, cs_eq_smul_vertical w hpw, h0, zero_smul]
    exact hgu₀ (linearIndepOn_finset_iff.mp hindS g hw0 u₀ hu₀)
  obtain ⟨t, htdef⟩ : ∃ t : ℚ, t = w (Fin.last m) := ⟨_, rfl⟩
  have ht' : t ≠ 0 := htdef ▸ ht
  obtain ⟨β, hβ⟩ : ∃ β : (Fin (m + 1) → ℤ) → ℚ, β = fun u => t⁻¹ * g u := ⟨_, rfl⟩
  have hrel : vertical = ∑ u ∈ σ, β u • toRatVec u := by
    have h1 : w = w (Fin.last m) • vertical := cs_eq_smul_vertical w hpw
    have h2 : ∑ u ∈ σ, β u • toRatVec u = t⁻¹ • w := by
      rw [hw, Finset.smul_sum, hβ]
      simp only [smul_smul]
    rw [h2, h1, ← htdef, smul_smul, inv_mul_cancel₀ ht', one_smul]
  
  have hne : ∀ u ∈ σ, β u ≠ 0 := by
    intro u hu hβu
    have hli : LinearIndepOn ℚ (fun v => projRat (toRatVec v))
        ((σ.erase u : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) :=
      hmin _ (Finset.erase_ssubset hu)
    have hsum : ∑ v ∈ σ.erase u, β v • projRat (toRatVec v) = 0 := by
      rw [Finset.sum_erase _ (by simp [hβu])]
      have hpv := cs_projRat_vertical (m := m)
      rw [hrel, cs_projRat_sum] at hpv
      simpa [cs_projRat_smul] using hpv
    have hall : ∀ v ∈ σ, β v = 0 := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu; exact hβu
      · exact linearIndepOn_finset_iff.mp hli β hsum v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    have hv0 : (vertical : Fin (m + 1) → ℚ) = 0 := by
      rw [hrel]
      exact Finset.sum_eq_zero (fun v hv => by simp [hall v hv])
    have hl := congrFun hv0 (Fin.last m)
    simp [vertical] at hl
  have hPN := coeff_pos_and_neg_nonempty hcob hσ hrel
  obtain ⟨up, hup⟩ := id hPN.1
  obtain ⟨un, hun⟩ := id hPN.2
  rw [Finset.mem_filter] at hup hun
  have hIpos : ProjectionIndependent (σ.filter (fun u => 0 < β u)) :=
    independent_filter hc _ ⟨un, hun.1, not_lt.mpr hun.2.le⟩
  have hIneg : ProjectionIndependent (σ.filter (fun u => β u < 0)) :=
    independent_filter hc _ ⟨up, hup.1, not_lt.mpr hup.2.le⟩
  
  have hcpos : ∀ u ∈ σ, 0 < CobordismSlice.projectionContent u := by
    intro u hu
    refine lt_of_le_of_ne (cs_content_nonneg u) (fun h0 => ?_)
    have hz : projRat (toRatVec u) = 0 := by rw [cs_projRat_toRatVec, ← h0, zero_smul]
    rcases lt_or_gt_of_ne (hne u hu) with h | h
    · have hLn : LinearIndependent ℚ (fun x : ((σ.filter (fun u => β u < 0) : Finset (Fin (m + 1) → ℤ)) :
          Set (Fin (m + 1) → ℤ)) => projRat (toRatVec (x : Fin (m + 1) → ℤ))) := hIneg
      exact LinearIndependent.ne_zero ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hu, h⟩)⟩ hLn hz
    · have hLp : LinearIndependent ℚ (fun x : ((σ.filter (fun u => 0 < β u) : Finset (Fin (m + 1) → ℤ)) :
          Set (Fin (m + 1) → ℤ)) => projRat (toRatVec (x : Fin (m + 1) → ℤ))) := hIpos
      exact LinearIndependent.ne_zero ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hu, h⟩)⟩ hLp hz
  
  obtain ⟨γ, hγ⟩ : ∃ γ : (Fin (m + 1) → ℤ) → ℚ,
      γ = fun u => β u * CobordismSlice.projectionContent u := ⟨_, rfl⟩
  have hγrel : ∑ w ∈ σ, γ w • toRatVec (CobordismSlice.primitiveProjection w) = 0 := by
    have hpv := cs_projRat_vertical (m := m)
    rw [hrel, cs_projRat_sum] at hpv
    rw [← hpv]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hγ, cs_projRat_smul, cs_projRat_toRatVec, smul_smul]
  have hγne : ∀ v ∈ σ, γ v ≠ 0 := fun v hv => by
    rw [hγ]; exact mul_ne_zero (hne v hv) (hcpos v hv).ne'
  have ha : 0 < γ up := by rw [hγ]; exact mul_pos hup.2 (hcpos up hup.1)
  have hγp : ∀ v ∈ σ, 0 < β v → γ v = γ up := by
    intro v hv hb
    have hvpos : 0 < γ v := by rw [hγ]; exact mul_pos hb (hcpos v hv)
    rcases coeff_eq_or_eq_neg hn hc hγrel hγne hup.1 hv with h | h
    · exact h
    · linarith
  have hγn : ∀ v ∈ σ, β v < 0 → γ v = - γ up := by
    intro v hv hb
    have hvneg : γ v < 0 := by rw [hγ]; exact mul_neg_of_neg_of_pos hb (hcpos v hv)
    rcases coeff_eq_or_eq_neg hn hc hγrel hγne hup.1 hv with h | h
    · linarith
    · exact h
  have hsplit : ∑ v ∈ σ.filter (fun u => 0 < β u), toRatVec (CobordismSlice.primitiveProjection v) =
      ∑ v ∈ σ.filter (fun u => β u < 0), toRatVec (CobordismSlice.primitiveProjection v) := by
    have hnotpos : σ.filter (fun u => ¬ 0 < β u) = σ.filter (fun u => β u < 0) := by
      refine Finset.filter_congr (fun v hv => ?_)
      constructor
      · intro h; exact lt_of_le_of_ne (not_lt.mp h) (hne v hv)
      · intro h; exact not_lt.mpr h.le
    have e1 : ∑ v ∈ σ.filter (fun u => 0 < β u), γ v • toRatVec (CobordismSlice.primitiveProjection v) =
        γ up • ∑ v ∈ σ.filter (fun u => 0 < β u), toRatVec (CobordismSlice.primitiveProjection v) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun v hv => by
        rw [hγp v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2])
    have e2 : ∑ v ∈ σ.filter (fun u => β u < 0), γ v • toRatVec (CobordismSlice.primitiveProjection v) =
        (- γ up) • ∑ v ∈ σ.filter (fun u => β u < 0), toRatVec (CobordismSlice.primitiveProjection v) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun v hv => by
        rw [hγn v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2])
    have h0 := hγrel
    rw [← Finset.sum_filter_add_sum_filter_not σ (fun u => 0 < β u), hnotpos, e1, e2, neg_smul,
      ← sub_eq_add_neg, ← smul_sub] at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ha.ne')
  have hZ : ∑ v ∈ σ.filter (fun u => 0 < β u), CobordismSlice.primitiveProjection v =
      ∑ v ∈ σ.filter (fun u => β u < 0), CobordismSlice.primitiveProjection v := by
    apply cs_toRatVec_injective
    rw [cs_toRatVec_sum, cs_toRatVec_sum]
    exact hsplit
  
  have hinj : ∀ T : Finset (Fin (m + 1) → ℤ), T ⊆ σ → ProjectionIndependent T →
      Set.InjOn (fun v => primitivePart (projInt v)) (T : Set (Fin (m + 1) → ℤ)) := by
    intro T hT hI u hu v hv huv
    by_contra huv'
    have hu' : u ∈ T := Finset.mem_coe.mp hu
    have hv' : v ∈ T := Finset.mem_coe.mp hv
    have hL : LinearIndepOn ℚ (fun v => projRat (toRatVec v)) (T : Set (Fin (m + 1) → ℤ)) := hI
    have hpp : CobordismSlice.primitiveProjection u = CobordismSlice.primitiveProjection v := huv
    obtain ⟨f, hf⟩ : ∃ f : (Fin (m + 1) → ℤ) → ℚ, f = fun x =>
        (if x = u then CobordismSlice.projectionContent v else 0) -
          (if x = v then CobordismSlice.projectionContent u else 0) := ⟨_, rfl⟩
    have hs : ∑ x ∈ T, f x • projRat (toRatVec x) = 0 := by
      rw [hf]
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', hu', hv', if_true]
      rw [cs_projRat_toRatVec u, cs_projRat_toRatVec v, hpp, smul_smul, smul_smul, mul_comm, sub_self]
    have hfu := linearIndepOn_finset_iff.mp hL f hs u hu'
    rw [hf] at hfu
    simp only [if_true, huv', if_false, sub_zero] at hfu
    exact (hcpos v (hT hv')).ne' hfu
  refine ⟨β, hrel, hne, hPN.1, hPN.2, hIpos, hIneg, ?_⟩
  unfold projImage
  rw [Finset.sum_image (hinj _ (Finset.filter_subset _ _) hIpos),
    Finset.sum_image (hinj _ (Finset.filter_subset _ _) hIneg)]
  exact hZ

end Desingularization.WeakFactorization.CircuitRelations
