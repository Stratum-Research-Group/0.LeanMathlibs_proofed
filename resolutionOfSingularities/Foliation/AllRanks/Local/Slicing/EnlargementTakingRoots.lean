import Foliation.AllRanks.Local.Slicing.EnlargeCoefficientFieldCore
import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.AllRanks.Local.Slicing.SliceEquationLemmas

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Polynomial

section Roots

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

set_option maxHeartbeats 800000 in
theorem exists_enlarge_with_roots (hac : IsAlgClosed E) (hacΩ : IsAlgClosed Ω) (hcΩ : CompleteSpace Ω) (C : RationalChart D)
    (hrat : C.IsOfRationalType) (N : ℕ) (hN : 0 < N) (s : Finset E) (hs : ∀ w ∈ s, IsUnitIn C.R w) :
    ∃ C₂ : RationalChart D, IsFiniteResidueEnlargement C C₂ ∧ C₂.IsOfRationalType ∧ ∀ w ∈ s, ∀ z : E, z ^ N = w → z ∈ C₂.R := by
  classical
  have hens := hrat.1.isHenselizationAtOrigin
  haveI hRl : IsLocalRing C.R := isLocalRing_of_isHenselizationAtOrigin hens
  obtain ⟨π, hπκ, -, hπm⟩ := exists_residue_retraction hens
  have hk : ∀ c ∈ C.κ, c ∈ C.R := hens.1
  let cz : E → E := fun w => if h : w ∈ C.R then ((π ⟨w, h⟩ : C.κ) : E) else 0
  let T : Finset E := (s.biUnion fun w => (nthRoots N (cz w)).toFinset) ∪ (nthRoots N (1 : E)).toFinset
  have hT : ∀ t ∈ T, ∃ M : ℕ, 0 < M ∧ t ^ M ∈ C.κ := by
    intro t ht
    refine ⟨N, hN, ?_⟩
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 h
      rw [Multiset.mem_toFinset, mem_nthRoots hN] at hw
      rw [hw]
      simp only [cz]
      split_ifs
      · exact (π _).2
      · exact C.κ.zero_mem
    · rw [Multiset.mem_toFinset, mem_nthRoots hN] at h
      rw [h]; exact C.κ.one_mem
  obtain ⟨R₂, hR, eps₂, hE, hrat₂⟩ := exists_enlarge_coeffFieldAdjoin hac hacΩ hcΩ C hrat T hT
  refine ⟨_, hE, hrat₂, fun w hw z hz => ?_⟩
  obtain ⟨hk₂, hHL₂, hy₂, hspan₂0, -⟩ := hrat₂.1.isHenselizationAtOrigin
  haveI : HenselianLocalRing R₂ := hHL₂
  haveI : IsLocalRing R₂ := HenselianLocalRing.toIsLocalRing
  have hspan₂ : Ideal.span (Set.range (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂).vars) = maximalIdeal R₂ := hspan₂0
  have hTR : ∀ t ∈ T, t ∈ R₂ := fun t ht => hk₂ t (mem_coeffFieldAdjoin_of_mem ht)
  obtain ⟨hwR, hw0, hwinv⟩ := hs w hw

  have hcz : cz w = ((π ⟨w, hwR⟩ : C.κ) : E) := by simp only [cz, dif_pos hwR]
  have hπu : IsUnit (π ⟨w, hwR⟩) := by
    have hu : IsUnit (⟨w, hwR⟩ : C.R) := IsUnit.of_mul_eq_one (⟨w⁻¹, hwinv⟩ : C.R) (Subtype.ext (mul_inv_cancel₀ hw0))
    exact hu.map π
  have hcz0 : cz w ≠ 0 := by
    rw [hcz]; intro h0
    exact hπu.ne_zero (Subtype.ext h0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (cz w) hN
  have hcT : c ∈ T := Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨w, hw, by
    rw [Multiset.mem_toFinset, mem_nthRoots hN]; exact hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hc; exact hcz0 hc.symm
  have hcR : c ∈ R₂ := hTR c hcT
  have hcinv : c⁻¹ ∈ R₂ := hk₂ _ ((coeffFieldAdjoin C.κ T).inv_mem (mem_coeffFieldAdjoin_of_mem hcT))
  let cR : R₂ := ⟨c, hcR⟩
  let wR : R₂ := ⟨w, hR hwR⟩

  have hmono : (X ^ N - Polynomial.C wR : R₂[X]).Monic := monic_X_pow_sub_C _ hN.ne'
  have hev : (X ^ N - Polynomial.C wR : R₂[X]).eval cR ∈ maximalIdeal R₂ := by

    have hczR : cz w ∈ C.R := by rw [hcz]; exact hk _ (π _).2
    let d : C.R := ⟨cz w, hczR⟩ - ⟨w, hwR⟩
    have hd : d ∈ maximalIdeal C.R := by
      rw [hπm, _root_.map_sub]
      have : π ⟨cz w, hczR⟩ = π ⟨w, hwR⟩ := by
        have := hπκ (π ⟨w, hwR⟩) (by rw [← hcz]; exact hczR)
        simpa [hcz] using this
      rw [this, sub_self]
    obtain ⟨_, _, _, hspan, _⟩ := hens
    rw [← hspan] at hd
    have h1 := Ideal.mem_map_of_mem (Subalgebra.inclusion hR) hd
    rw [Ideal.map_span] at h1
    have h2 : Subalgebra.inclusion hR d ∈ maximalIdeal R₂ := by
      rw [← hspan₂]
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨v, Subtype.ext (vars_enlarge C (coeffFieldAdjoin C.κ T) R₂ hR eps₂ v)⟩
    have e : (X ^ N - Polynomial.C wR : R₂[X]).eval cR = Subalgebra.inclusion hR d := by
      apply Subtype.ext
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      show c ^ N - w = cz w - w
      rw [hc]
    rw [e]; exact h2
  have hder : IsUnit ((derivative (X ^ N - Polynomial.C wR : R₂[X])).eval cR) := by
    have e : (derivative (X ^ N - Polynomial.C wR : R₂[X])).eval cR = (N : R₂) * cR ^ (N - 1) := by
      simp [derivative_X_pow]
    rw [e]
    refine IsUnit.mul ?_ (IsUnit.pow _ ?_)
    · have : (N : R₂) = algebraMap k R₂ (N : k) := by simp
      rw [this]
      exact (IsUnit.mk0 (N : k) (Nat.cast_ne_zero.2 hN.ne')).map _
    · exact IsUnit.of_mul_eq_one (⟨c⁻¹, hcinv⟩ : R₂) (Subtype.ext (mul_inv_cancel₀ hc0))
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian _ hmono cR hev hder
  have haN : ((a : R₂) : E) ^ N = w := by
    have := congrArg (fun x : R₂ => (x : E)) ha
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
    have := congrArg (fun x : R₂ => (x : E)) ha
    simpa using this
  have ha0 : ((a : R₂) : E) ≠ 0 := by
    intro h0; rw [h0, zero_pow hN.ne'] at haN; exact hw0 haN.symm
  have hq : (z / (a : E)) ^ N = 1 := by rw [div_pow, hz, haN, div_self hw0]
  have hqT : z / (a : E) ∈ T := Finset.mem_union_right _ (by rw [Multiset.mem_toFinset, mem_nthRoots hN]; exact hq)
  have : z = z / (a : E) * (a : E) := by field_simp
  show z ∈ R₂
  rw [this]
  exact R₂.mul_mem (hTR _ hqT) a.2

end Roots

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts Slicing

theorem boundaryRoots_mem_after_enlarge_holds (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    KummerUnitsLieInChart k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hS hP M1 N1 ep hR1
  have hv := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity
  have hrat := hS.isOfRationalType
  have hmp : 0 < C.chartRootOrder := hrat.2.1.2.1
  classical
  let s : Finset E := Finset.univ.image fun b => ep b ^ C.chartRootOrder
  have hs : ∀ w ∈ s, IsUnitIn C.R w := by
    intro w hw
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
    exact isUnitIn_mono inf_le_left (hR1.2.2.2.1 b)
  obtain ⟨C₂, hE, hrat₂, hroots⟩ := exists_enlarge_with_roots hv.isAlgClosed hv.algClosedΩ hv.completeSpace C hrat C.chartRootOrder hmp s hs
  exact ⟨C₂, hE, hrat₂, fun b => hroots _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩) (ep b) rfl⟩

end Foliation.AllRanks.Local.Slicing
