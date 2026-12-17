import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts AddMonoidAlgebra

noncomputable section

section

variable {R : Type u} [CommRing R] {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}

def IsCoactionStable (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) (I : Ideal R) : Prop :=
  I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))

lemma single_mem_map_algebraMap {I : Ideal R} (g : ℤ × ℤ) {r : R} (hr : r ∈ I) :
    (single g r : AddMonoidAlgebra R (ℤ × ℤ)) ∈ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))) := by
  have e : (single g r : AddMonoidAlgebra R (ℤ × ℤ)) =
      single g 1 * algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) r := by
    simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.single_mul_single]
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)

lemma isCoactionStable_of_coeff {I : Ideal R} (hI : ∀ x ∈ I, ∀ g, (γ x).coeff g ∈ I) : IsCoactionStable γ I := by
  unfold IsCoactionStable
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, ← AddMonoidAlgebra.sum_coeff_single (γ x), Finsupp.sum]
  exact Ideal.sum_mem _ fun g _ => single_mem_map_algebraMap g (hI x hx g)

lemma coeff_mem_of_isCoactionStable {I : Ideal R} (hI : IsCoactionStable γ I) {x : R} (hx : x ∈ I) (g : ℤ × ℤ) : (γ x).coeff g ∈ I := by
  exact coeff_coaction_mem I hI hx g

lemma isCoactionStable_sup {I J : Ideal R} (hI : IsCoactionStable γ I) (hJ : IsCoactionStable γ J) : IsCoactionStable γ (I ⊔ J) := by
  unfold IsCoactionStable at *
  rw [Ideal.map_sup]
  exact sup_le (hI.trans (Ideal.map_mono le_sup_left)) (hJ.trans (Ideal.map_mono le_sup_right))

lemma isCoactionStable_iSup {ι : Sort*} {I : ι → Ideal R} (h : ∀ i, IsCoactionStable γ (I i)) : IsCoactionStable γ (⨆ i, I i) := by
  unfold IsCoactionStable at *
  rw [Ideal.map_iSup]
  exact iSup_le fun i => (h i).trans (Ideal.map_mono (le_iSup I i))

lemma isCoactionStable_mul {I J : Ideal R} (hI : IsCoactionStable γ I) (hJ : IsCoactionStable γ J) : IsCoactionStable γ (I * J) := by
  unfold IsCoactionStable at *
  rw [Ideal.map_mul, Ideal.map_mul]
  exact Ideal.mul_mono hI hJ

lemma isCoactionStable_inf {I J : Ideal R} (hI : IsCoactionStable γ I) (hJ : IsCoactionStable γ J) : IsCoactionStable γ (I ⊓ J) := by
  refine isCoactionStable_of_coeff fun x hx g => ?_
  exact Ideal.mem_inf.mpr ⟨coeff_mem_of_isCoactionStable hI (Ideal.mem_inf.mp hx).1 g,
    coeff_mem_of_isCoactionStable hJ (Ideal.mem_inf.mp hx).2 g⟩

lemma isCoactionStable_annihilator (h : IsTorusCoaction γ) {I : Ideal R} (hI : IsCoactionStable γ I) : IsCoactionStable γ (Submodule.annihilator I) := by
  refine isCoactionStable_of_coeff fun x hx g => ?_
  rw [Submodule.mem_annihilator] at hx ⊢
  intro y hy
  have key : ∀ d : ℤ × ℤ, (γ x).coeff g * (γ y).coeff d = 0 := by
    intro d
    have hz : (γ y).coeff d ∈ I := coeff_mem_of_isCoactionStable hI hy d
    have h0 : x * (γ y).coeff d = 0 := by simpa using hx _ hz
    have e : (γ (x * (γ y).coeff d)).coeff (g + d) = (γ x).coeff g * (γ y).coeff d := by
      rw [map_mul, h.apply_coeff y d, AddMonoidAlgebra.coeff_mul_single_add]
    rw [← e, h0]
    simp
  rw [smul_eq_mul, h.sum_coeff_eq y, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun d _ => key d

lemma isCoactionStable_fittingShape (h : IsTorusCoaction γ) (t : R) (I₀ : Ideal R) (F G : ℕ → Ideal R) (ht : IsCoactionStable γ (Ideal.span {t}))
    (h₀ : IsCoactionStable γ I₀) (hF : ∀ D, IsCoactionStable γ (F D)) (hG : ∀ D, IsCoactionStable γ (G D)) :
    IsCoactionStable γ (Ideal.span {t} * (I₀ ⊔ ⨆ D : ℕ, (Submodule.annihilator (F D) ⊓ G D))) := by
  exact isCoactionStable_mul ht (isCoactionStable_sup h₀ (isCoactionStable_iSup fun D =>
    isCoactionStable_inf (isCoactionStable_annihilator h (hF D)) (hG D)))

theorem comap_span_image_of_coact (h : IsTorusCoaction γ) {R₀ : Type*} [CommRing R₀] (ρ : R₀ →+* R)
    (hinj : Function.Injective ρ) (hρ : ∀ z, γ z = single 0 z ↔ z ∈ Set.range ρ) (S₀ : Set R₀) :
    Ideal.comap ρ (Ideal.span (ρ '' S₀)) = Ideal.span S₀ := by
  have hdeg : ∀ a : R, ∃ w, ρ w = (γ a).coeff 0 := fun a => (hρ _).1 (h.apply_coeff a 0)
  have hs : ∀ s : R₀, γ (ρ s) = single 0 (ρ s) := fun s => (hρ _).2 ⟨s, rfl⟩
  apply le_antisymm
  · intro z hz
    rw [Ideal.mem_comap] at hz
    have key : ∀ y ∈ Ideal.span (ρ '' S₀), ∀ a : R,
        ∃ w ∈ Ideal.span S₀, ρ w = (γ (a * y)).coeff 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs0, rfl⟩ := hy
        intro a
        obtain ⟨w, hw⟩ := hdeg a
        refine ⟨w * s, Ideal.mul_mem_left _ _ (Ideal.subset_span hs0), ?_⟩
        rw [map_mul ρ, map_mul γ, hs, AddMonoidAlgebra.coeff_mul_single_zero, hw]
      | zero =>
        intro a
        exact ⟨0, Ideal.zero_mem _, by simp⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        intro a
        obtain ⟨w₁, hw₁, e₁⟩ := ih₁ a
        obtain ⟨w₂, hw₂, e₂⟩ := ih₂ a
        refine ⟨w₁ + w₂, Ideal.add_mem _ hw₁ hw₂, ?_⟩
        rw [map_add ρ, e₁, e₂, mul_add, map_add γ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      | smul b y _ ih =>
        intro a
        obtain ⟨w, hw, e⟩ := ih (a * b)
        exact ⟨w, hw, by rw [e, smul_eq_mul, mul_assoc]⟩
    obtain ⟨w, hw, e⟩ := key _ hz 1
    rw [one_mul, hs z] at e
    have hwz : ρ w = ρ z := by rw [e]; simp
    exact hinj hwz ▸ hw
  · exact Ideal.map_le_iff_le_comap.mp (Ideal.map_span ρ S₀).le

end

section

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

def blowupCenterIdealShift (Q : BigradedData A K) (l : ℕ) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Ideal (Q.Chart h₁ h₂) :=
  Ideal.span {Q.chartParameter h₁ h₂} * (chartFittingIdeal k Q h₁ h₂ l ⊔
    ⨆ D : ℕ, (Submodule.annihilator (chartFittingIdeal k Q h₁ h₂ (D + l)) ⊓ chartFittingIdeal k Q h₁ h₂ (D + 1 + l)))

variable [Algebra.FiniteType k A] (Q : BigradedData A K)
variable {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))

lemma isCoactionStable_chartFittingIdeal (hFG : Q.bigradedAlgebra.FG) (D : ℕ) : IsCoactionStable (chartCoaction Q h₁ h₂) (chartFittingIdeal k Q h₁ h₂ D) := by
  exact map_chartCoaction_fitting_le Q h₁ h₂ k hFG D

lemma isCoactionStable_blowupCenterIdeal (hFG : Q.bigradedAlgebra.FG) : IsCoactionStable (chartCoaction Q h₁ h₂) (normalizedChartIdeal k Q h₁ h₂) := by
  have hT := chartCoaction_isTorusCoaction Q h₁ h₂
  show IsCoactionStable (chartCoaction Q h₁ h₂) (Ideal.span {Q.chartParameter h₁ h₂} *
    (chartFittingIdeal k Q h₁ h₂ 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (chartFittingIdeal k Q h₁ h₂ (D + 0)) ⊓
      chartFittingIdeal k Q h₁ h₂ (D + 1 + 0))))
  exact isCoactionStable_fittingShape hT _ _ (fun D => chartFittingIdeal k Q h₁ h₂ (D + 0))
    (fun D => chartFittingIdeal k Q h₁ h₂ (D + 1 + 0))
    (map_chartCoaction_span_exceptionalGenerator_le Q h₁ h₂)
    (isCoactionStable_chartFittingIdeal k Q h₁ h₂ hFG 0)
    (fun D => isCoactionStable_chartFittingIdeal k Q h₁ h₂ hFG (D + 0))
    (fun D => isCoactionStable_chartFittingIdeal k Q h₁ h₂ hFG (D + 1 + 0))

omit [Algebra.FiniteType k A] in
lemma map_comap_of_isCoactionStable {R₀ : Type*} [CommRing R₀] (ρ : R₀ →+* Q.Chart h₁ h₂)
    (hρ : ∀ z : Q.Chart h₁ h₂, (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) →
        z ∈ Set.range ρ) (I : Ideal (Q.Chart h₁ h₂)) (hI : IsCoactionStable (chartCoaction Q h₁ h₂) I) :
    Ideal.map ρ (Ideal.comap ρ I) = I := by
  have hT := chartCoaction_isTorusCoaction Q h₁ h₂
  obtain ⟨U₁, hU₁⟩ := isUnit_firstGenerator Q h₁ h₂
  obtain ⟨U₂, hU₂⟩ := isUnit_secondGenerator Q h₁ h₂
  refine map_comap_eq_of_homogeneous hT U₁ U₂ ?_ ?_ ρ ?_ I hI
  · rw [hU₁]
    exact chartCoaction_firstGenerator Q h₁ h₂
  · rw [hU₂]
    exact chartCoaction_secondGenerator Q h₁ h₂
  · intro z hz
    obtain ⟨j, x, hx, rfl⟩ := exists_eq_of_chartCoaction_degree_zero Q h₁ h₂ z hz
    exact hρ _ ⟨j, x, hx, rfl⟩

theorem map_comap_blowupCenterIdeal (hFG : Q.bigradedAlgebra.FG) {R₀ : Type*} [CommRing R₀] (ρ : R₀ →+* Q.Chart h₁ h₂)
    (hρ : ∀ z : Q.Chart h₁ h₂, (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) →
        z ∈ Set.range ρ) :
    Ideal.map ρ (Ideal.comap ρ (normalizedChartIdeal k Q h₁ h₂)) = normalizedChartIdeal k Q h₁ h₂ := by
  exact map_comap_of_isCoactionStable Q h₁ h₂ ρ hρ _ (isCoactionStable_blowupCenterIdeal k Q h₁ h₂ hFG)

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
