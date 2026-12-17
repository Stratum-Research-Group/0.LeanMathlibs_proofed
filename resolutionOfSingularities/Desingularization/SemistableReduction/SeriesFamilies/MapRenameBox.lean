import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.SeriesFamilies.LaurentFractions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

noncomputable def box (ρ D : ℕ) : Finset (Fin ρ →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin ρ => Finset.range (D + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

theorem mem_box {ρ D : ℕ} (α : Fin ρ →₀ ℕ) : α ∈ box ρ D ↔ ∀ i, α i ≤ D := by
  simp only [box, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range, Function.Embedding.coeFn_mk]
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

noncomputable def pairMonomial (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) : MvPowerSeries σ K :=
  ∏ i, F i ^ α i * G i ^ (D - α i)

theorem support_subset_box {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : ∀ i, q.degreeOf i ≤ D) : q.support ⊆ box ρ D := by
  intro α hα
  rw [mem_box]
  intro i
  exact (MvPolynomial.degreeOf_le_iff.mp (hq i)) α hα

theorem homogeneousForm_eq_sum_box {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ box ρ D) (F G : Fin ρ → MvPowerSeries σ K) :
    homogeneousForm q D F G = ∑ α ∈ box ρ D, C (q.coeff α) * pairMonomial D F G α := by
  unfold homogeneousForm pairMonomial
  apply Finset.sum_subset hq
  intro α _ hα
  rw [MvPolynomial.notMem_support_iff.mp hα, map_zero, zero_mul]

theorem coeff_homogeneousForm {q : MvPolynomial (Fin ρ) K} {D : ℕ} (hq : q.support ⊆ box ρ D) (F G : Fin ρ → MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff d (homogeneousForm q D F G) = ∑ a : box ρ D, q.coeff a.1 * coeff d (pairMonomial D F G a.1) := by
  rw [homogeneousForm_eq_sum_box hq, map_sum]
  rw [← Finset.sum_coe_sort (box ρ D)]
  simp only [coeff_C_mul]

noncomputable def polynomialOnBox (D : ℕ) (g : box ρ D → K) : MvPolynomial (Fin ρ) K :=
  ∑ a : box ρ D, MvPolynomial.monomial a.1 (g a)

theorem coeff_polynomialOnBox {D : ℕ} (g : box ρ D → K) (β : Fin ρ →₀ ℕ) :
    (polynomialOnBox D g).coeff β = if h : β ∈ box ρ D then g ⟨β, h⟩ else 0 := by
  classical
  unfold polynomialOnBox
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨β, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hb'; exact hb (Subtype.ext hb')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro rfl; exact h b.2

theorem coeff_polynomialOnBox_coe {D : ℕ} (g : box ρ D → K) (a : box ρ D) : (polynomialOnBox D g).coeff a.1 = g a := by
  rw [coeff_polynomialOnBox, dif_pos a.2]

theorem support_polynomialOnBox_subset {D : ℕ} (g : box ρ D → K) : (polynomialOnBox D g).support ⊆ box ρ D := by
  intro β hβ
  by_contra h
  rw [MvPolynomial.mem_support_iff, coeff_polynomialOnBox, dif_neg h] at hβ
  exact hβ rfl

theorem degreeOf_polynomialOnBox_le {D : ℕ} (g : box ρ D → K) (i : Fin ρ) : (polynomialOnBox D g).degreeOf i ≤ D := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro β hβ
  exact (mem_box β).mp (support_polynomialOnBox_subset g hβ) i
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
    apply LinearMap.ext; intro x
    rw [hfx x]
    simp [hne]
  obtain ⟨d, hd⟩ := hP c hex
  have hmem : v d ∈ LinearMap.ker f := hWf (Submodule.subset_span ⟨d, rfl⟩)
  rw [LinearMap.mem_ker, hfx] at hmem
  apply hd
  rw [← hmem]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem eq_zero_of_sum_mul_map_eq_zero_of_span_eq_top {κ' : Type u} [Field κ'] (f : κ →+* κ') {ι Δ : Type} [Fintype ι] [DecidableEq ι] (v : Δ → ι → κ)
    (hsp : Submodule.span κ (Set.range v) = ⊤) (g : ι → κ') (hg : ∀ d, ∑ i, g i * f (v d i) = 0) : ∀ i, g i = 0 := by
  intro i₀
  have hmem : (fun j => if i₀ = j then (1 : κ) else 0) ∈ Submodule.span κ (Set.range v) := by rw [hsp]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hci : ∀ i, ∑ d ∈ c.support, c d * v d i = if i₀ = i then 1 else 0 := by
    intro i
    have := congrFun hc i
    simpa [Finsupp.sum, Finset.sum_apply] using this
  have h1 : g i₀ = ∑ i, g i * f (if i₀ = i then 1 else 0) := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [h1]
  simp_rw [← hci, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  have : ∀ i, g i * (f (c d) * f (v d i)) = f (c d) * (g i * f (v d i)) := fun i => by ring
  simp_rw [this, ← Finset.mul_sum, hg d, mul_zero]

end

section
variable {κ κ' : Type u} [Field κ] [Field κ'] (f : κ →+* κ') {σ σ' : Type} (e : σ ↪ σ')

noncomputable def mapRename (P : MvPowerSeries σ κ) : MvPowerSeries σ' κ' := MvPowerSeries.rename e (map f P)

theorem mapRename_mul (P Q : MvPowerSeries σ κ) : mapRename f e (P * Q) = mapRename f e P * mapRename f e Q := by
  unfold mapRename; rw [map_mul, map_mul]

theorem mapRename_pow (P : MvPowerSeries σ κ) (n : ℕ) : mapRename f e (P ^ n) = mapRename f e P ^ n := by
  unfold mapRename; rw [map_pow, map_pow]

theorem mapRename_prod {ι : Type*} (s : Finset ι) (P : ι → MvPowerSeries σ κ) : mapRename f e (∏ i ∈ s, P i) = ∏ i ∈ s, mapRename f e (P i) := by
  unfold mapRename; rw [map_prod, map_prod]

theorem coeff_mapRename_embDomain (P : MvPowerSeries σ κ) (d : σ →₀ ℕ) : coeff (Finsupp.embDomain e d) (mapRename f e P) = f (coeff d P) := by
  unfold mapRename; rw [coeff_embDomain_rename, coeff_map]

theorem mapRename_ne_zero {P : MvPowerSeries σ κ} (h : P ≠ 0) : mapRename f e P ≠ 0 := by
  intro h0
  apply h
  ext d
  have := coeff_mapRename_embDomain f e P d
  rw [h0, map_zero] at this
  rw [map_zero]
  exact (map_eq_zero_iff f f.injective).mp this.symm

theorem pairMonomial_mapRename {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ κ) (α : Fin ρ →₀ ℕ) :
    pairMonomial D (fun i => mapRename f e (F i)) (fun i => mapRename f e (G i)) α = mapRename f e (pairMonomial D F G α) := by
  unfold pairMonomial; rw [mapRename_prod]; simp only [mapRename_mul, mapRename_pow]

theorem ratiosAlgebraicallyIndependent_mapRename {t : ℕ} {A B : Fin t → MvPowerSeries σ κ} (h : RatiosAlgebraicallyIndependent A B) :
    RatiosAlgebraicallyIndependent (fun i => mapRename f e (A i)) (fun i => mapRename f e (B i)) := by
  classical
  refine ⟨fun i => mapRename_ne_zero f e (h.1 i), fun D q' hq' hd h0 => hq' ?_⟩
  set v : (σ →₀ ℕ) → box t D → κ := fun d a => coeff d (pairMonomial D A B a.1) with hv
  have hsp : Submodule.span κ (Set.range v) = ⊤ := by
    apply span_range_eq_top_of_forall_exists_sum_ne_zero
    intro c hc
    by_contra hno
    simp only [not_exists, not_not] at hno
    obtain ⟨a, ha⟩ := hc
    apply h.2 D (polynomialOnBox D c) (fun h0 => ha (by rw [← coeff_polynomialOnBox_coe c a, h0, MvPolynomial.coeff_zero_apply])) (degreeOf_polynomialOnBox_le c)
    ext d
    rw [coeff_homogeneousForm (support_polynomialOnBox_subset c), map_zero]
    simp only [coeff_polynomialOnBox_coe]
    exact hno d
  have hk := eq_zero_of_sum_mul_map_eq_zero_of_span_eq_top f v hsp (fun a => q'.coeff a.1) (fun d => by
    have := congrArg (coeff (Finsupp.embDomain e d)) h0
    rw [coeff_homogeneousForm (support_subset_box hd), map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pairMonomial_mapRename, coeff_mapRename_embDomain])
  ext β
  rw [MvPolynomial.coeff_zero_apply]
  by_cases hβ : β ∈ box t D
  · exact hk ⟨β, hβ⟩
  · by_contra hne
    exact hβ (support_subset_box hd (MvPolynomial.mem_support_iff.mpr hne))

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
