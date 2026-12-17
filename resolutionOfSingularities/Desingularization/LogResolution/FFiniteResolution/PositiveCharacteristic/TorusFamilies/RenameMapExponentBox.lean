import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RatiosAlgebraicIndependence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

noncomputable def exponentBox (ρ D : ℕ) : Finset (Fin ρ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin ρ => Finset.range (D + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

theorem mem_exponentBox {ρ D : ℕ} (α : Fin ρ →₀ ℕ) : α ∈ exponentBox ρ D ↔ ∀ i, α i ≤ D := by
  simp only [exponentBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    have := hf i
    show f i ≤ D
    omega
  · intro h
    refine ⟨α, fun i => Nat.lt_succ_of_le (h i), ?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply α

section
variable {K : Type u} [Field K] {σ : Type} {ρ : ℕ}

noncomputable def monomialProduct (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) : MvPowerSeries σ K :=
  ∏ i, F i ^ α i * G i ^ (D - α i)

theorem support_subset_exponentBox {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : ∀ i, q.degreeOf i ≤ D) : q.support ⊆ exponentBox ρ D := by
  intro α hα
  rw [mem_exponentBox]
  intro i
  exact (MvPolynomial.degreeOf_le_iff.mp (hq i)) α hα

theorem homogenizedSum_eq_sum_exponentBox {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ exponentBox ρ D) (F G : Fin ρ → MvPowerSeries σ K) :
    homogenizedSum q D F G = ∑ α ∈ exponentBox ρ D, C (q.coeff α) * monomialProduct D F G α := by
  unfold homogenizedSum monomialProduct
  apply Finset.sum_subset hq
  intro α _ hα
  rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul]

theorem coeff_homogenizedSum {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ exponentBox ρ D) (F G : Fin ρ → MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff d (homogenizedSum q D F G) = ∑ a : exponentBox ρ D, q.coeff a.1 * coeff d (monomialProduct D F G a.1) := by
  rw [homogenizedSum_eq_sum_exponentBox hq, map_sum]
  rw [← Finset.sum_coe_sort (exponentBox ρ D)]
  simp only [coeff_C_mul]

noncomputable def polynomialOnBox (D : ℕ) (g : exponentBox ρ D → K) : MvPolynomial (Fin ρ) K :=
  ∑ a : exponentBox ρ D, MvPolynomial.monomial a.1 (g a)

theorem coeff_polynomialOnBox {D : ℕ} (g : exponentBox ρ D → K) (β : Fin ρ →₀ ℕ) :
    (polynomialOnBox D g).coeff β = if h : β ∈ exponentBox ρ D then g ⟨β, h⟩ else 0 := by
  classical
  unfold polynomialOnBox
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Subtype.ext hb')
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro rfl
    exact h b.2

theorem coeff_polynomialOnBox_coe {D : ℕ} (g : exponentBox ρ D → K) (a : exponentBox ρ D) : (polynomialOnBox D g).coeff a.1 = g a := by
  rw [coeff_polynomialOnBox, dif_pos a.2]

theorem support_polynomialOnBox_subset {D : ℕ} (g : exponentBox ρ D → K) : (polynomialOnBox D g).support ⊆ exponentBox ρ D := by
  intro β hβ
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_polynomialOnBox, dif_neg h] at hβ
  exact hβ rfl

theorem degreeOf_polynomialOnBox_le {D : ℕ} (g : exponentBox ρ D → K) (i : Fin ρ) : (polynomialOnBox D g).degreeOf i ≤ D := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro β hβ
  exact (mem_exponentBox β).mp (support_polynomialOnBox_subset g hβ) i
end

section
variable {κ : Type u} [Field κ]

theorem span_range_eq_top_of_forall_exists_sum_ne_zero {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → κ)
    (hP : ∀ c : ι → κ, (∃ i, c i ≠ 0) → ∃ d, ∑ i, c i * v d i ≠ 0) :
    Submodule.span κ (Set.range v) = ⊤ := by
  by_contra hW
  obtain ⟨f, hf0, hWf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hW)
  set c : ι → κ := fun i => f (fun j => if i = j then 1 else 0) with hc
  have hfx : ∀ x : ι → κ, f x = ∑ i, x i * c i := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [map_sum, map_smul, smul_eq_mul, hc]
  have hex : ∃ i, c i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hf0
    apply LinearMap.ext
    intro x
    rw [hfx x]
    simp [hne]
  obtain ⟨d, hd⟩ := hP c hex
  have hmem : v d ∈ LinearMap.ker f := hWf (Submodule.subset_span ⟨d, rfl⟩)
  rw [LinearMap.mem_ker, hfx] at hmem
  apply hd
  rw [← hmem]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem eq_zero_of_span_eq_top_of_sum_map_eq_zero {κ' : Type u} [Field κ'] (f : κ →+* κ') {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → κ)
    (hsp : Submodule.span κ (Set.range v) = ⊤) (g : ι → κ') (hg : ∀ d, ∑ i, g i * f (v d i) = 0) : ∀ i, g i = 0 := by
  intro i₀
  have hmem : (fun j => if i₀ = j then (1 : κ) else 0) ∈ Submodule.span κ (Set.range v) := by
    rw [hsp]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hci : ∀ i, ∑ d ∈ c.support, c d * v d i = if i₀ = i then 1 else 0 := by
    intro i
    have := congrFun hc i
    simpa [Finsupp.sum, Finset.sum_apply] using this
  have h1 : g i₀ = ∑ i, g i * f (if i₀ = i then 1 else 0) := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [h1]
  simp_rw [← hci, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  have : ∀ i, g i * (f (c d) * f (v d i)) = f (c d) * (g i * f (v d i)) := fun i => by ring
  simp_rw [this, ← Finset.mul_sum, hg d, mul_zero]

end

section
variable {κ κ' : Type u} [Field κ] [Field κ'] (f : κ →+* κ') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def renameMap (P : MvPowerSeries σ κ) : MvPowerSeries σ' κ' := rename e (map f P)

theorem renameMap_mul (P Q : MvPowerSeries σ κ) : renameMap f e (P * Q) = renameMap f e P * renameMap f e Q := by
  unfold renameMap
  rw [map_mul, map_mul]

theorem renameMap_pow (P : MvPowerSeries σ κ) (n : ℕ) : renameMap f e (P ^ n) = renameMap f e P ^ n := by
  unfold renameMap
  rw [map_pow, map_pow]

theorem renameMap_prod {ι : Type*} (s : Finset ι) (P : ι → MvPowerSeries σ κ) : renameMap f e (∏ i ∈ s, P i) = ∏ i ∈ s, renameMap f e (P i) := by
  unfold renameMap
  rw [map_prod, map_prod]

theorem coeff_renameMap_embDomain (P : MvPowerSeries σ κ) (d : σ →₀ ℕ) : coeff (Finsupp.embDomain e d) (renameMap f e P) = f (coeff d P) := by
  unfold renameMap
  rw [coeff_embDomain_rename, coeff_map]

theorem renameMap_ne_zero {P : MvPowerSeries σ κ} (h : P ≠ 0) : renameMap f e P ≠ 0 := by
  intro h0
  apply h
  ext d
  have := coeff_renameMap_embDomain f e P d
  rw [h0, map_zero] at this
  rw [map_zero]
  exact (map_eq_zero_iff f f.injective).mp this.symm

theorem monomialProduct_renameMap {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ κ) (α : Fin ρ →₀ ℕ) :
    monomialProduct D (fun i => renameMap f e (F i)) (fun i => renameMap f e (G i)) α = renameMap f e (monomialProduct D F G α) := by
  unfold monomialProduct
  rw [renameMap_prod]
  simp only [renameMap_mul, renameMap_pow]

theorem ratiosAlgebraicallyIndependent_renameMap {t : ℕ} {A B : Fin t → MvPowerSeries σ κ} (h : RatiosAlgebraicallyIndependent A B) :
    RatiosAlgebraicallyIndependent (fun i => renameMap f e (A i)) (fun i => renameMap f e (B i)) := by
  classical
  refine ⟨fun i => renameMap_ne_zero f e (h.1 i), fun D q' hq' hd h0 => hq' ?_⟩
  set v : (σ →₀ ℕ) → exponentBox t D → κ := fun d a => coeff d (monomialProduct D A B a.1) with hv
  have hsp : Submodule.span κ (Set.range v) = ⊤ := by
    apply span_range_eq_top_of_forall_exists_sum_ne_zero
    intro c hc
    by_contra hno
    simp only [not_exists, not_not] at hno
    obtain ⟨a, ha⟩ := hc
    apply h.2 D (polynomialOnBox D c) (fun h0 => ha (by rw [← coeff_polynomialOnBox_coe c a, h0, MvPolynomial.coeff_zero_apply])) (degreeOf_polynomialOnBox_le c)
    ext d
    rw [coeff_homogenizedSum (support_polynomialOnBox_subset c), map_zero]
    simp only [coeff_polynomialOnBox_coe]
    exact hno d
  have hk := eq_zero_of_span_eq_top_of_sum_map_eq_zero f v hsp (fun a => q'.coeff a.1) (fun d => by
    have := congrArg (coeff (Finsupp.embDomain e d)) h0
    rw [coeff_homogenizedSum (support_subset_exponentBox hd), map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [monomialProduct_renameMap, coeff_renameMap_embDomain])
  ext β
  rw [MvPolynomial.coeff_zero_apply]
  by_cases hβ : β ∈ exponentBox t D
  · exact hk ⟨β, hβ⟩
  · by_contra hne
    exact hβ (support_subset_exponentBox hd (MvPolynomial.mem_support_iff.mpr hne))

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
