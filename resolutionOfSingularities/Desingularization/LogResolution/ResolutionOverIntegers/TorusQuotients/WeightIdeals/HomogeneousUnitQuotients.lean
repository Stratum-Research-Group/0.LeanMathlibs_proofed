import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NonUnitsImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

theorem monomial_eq_prod_pow_of_nonneg {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {F : K}
    (C : LogCoordinates R (spanIn R {F})) {a : Fin C.r → ℤ} (ha : ∀ j, 0 ≤ a j) :
    monomial C a = ∏ j, (C.e j : K) ^ (a j).toNat := by
  unfold monomial
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (ha j), zpow_natCast, Int.toNat_natCast]

theorem isUnitIn_div_of_mem_spanIn_of_mem_spanIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {t e : K}
    (ht0 : t ≠ 0) (he0 : e ≠ 0) (h1 : t ∈ spanIn R {e}) (h2 : e ∈ spanIn R {t}) : IsUnitIn R (t / e) := by
  obtain ⟨α, hα, rfl⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨β, hβ, hβe⟩ := mem_spanIn_singleton_iff.1 h2
  have hα0 : α ≠ 0 := by rintro rfl; exact ht0 (zero_mul _)
  refine ⟨by rw [mul_div_cancel_right₀ _ he0]; exact hα, by rw [mul_div_cancel_right₀ _ he0]; exact hα0, ?_⟩
  rw [mul_div_cancel_right₀ _ he0]
  have : α * β = 1 := by
    have : e * (α * β - 1) = 0 := by rw [mul_sub, mul_one]; nth_rewrite 2 [hβe]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h he0
    · exact sub_eq_zero.1 h
  rw [inv_eq_of_mul_eq_one_right this]; exact hβ

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''} [GradedRing (weightSubmodule (K' := K') T E)]

theorem exists_homogeneous_mem_isUnitIn_div_chartUnits (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hM0 : MonomialIdealIntersectColonPrime k) (hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E) {mm : Ideal E}
    (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {F : K''}
    (hFE : F ∈ E) (hFh : HasWeight (K' := K') T 0 F) (hF0 : F ≠ 0)
    (C : LogCoordinates (localizationAt E mm) (spanIn (localizationAt E mm) {F})) (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (i : Fin C.r) :
    ∃ x : K'', ∃ hx : x ∈ E, (∃ l, HasWeight (K' := K') T l x) ∧ (⟨x, hx⟩ : E) ∈ mm ∧
      IsUnitIn (localizationAt E mm) (x / C.e i) := by
  classical
  have hp := hm.isPrime
  have hle : E ≤ (localizationAt E mm) := le_localizationAt E mm
  letI : Algebra E (localizationAt E mm) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI hloc := NormalAffineChart.isLocalization_atPrime_localizationAt hp hle
  have hpt : IsChartPoint (localizationAt E mm) := ⟨E, hE, mm, hp, rfl⟩
  have hFR : F ∈ (localizationAt E mm) := hle hFE
  obtain ⟨-, -, h3⟩ := hM0 K'' (principalIdeal F) (localizationAt E mm) C hpt hC
  obtain ⟨h1i, hpr⟩ := h3 {i}
  have hbd : ∀ z : K'', z ∈ spanIn (localizationAt E mm) {(C.e i : K'')} → z ∈ boundaryStratumIdeal (localizationAt E mm) C.boundaryEquation {i} := by
    intro z hz; simp only [boundaryStratumIdeal, LogCoordinates.boundaryEquation, Set.image_singleton]; exact hz
  have hbd' : ∀ z : K'', z ∈ boundaryStratumIdeal (localizationAt E mm) C.boundaryEquation {i} → z ∈ spanIn (localizationAt E mm) {(C.e i : K'')} := by
    intro z hz; simp only [boundaryStratumIdeal, LogCoordinates.boundaryEquation, Set.image_singleton] at hz; exact hz
  replace h1i : (1 : K'') ∉ spanIn (localizationAt E mm) {(C.e i : K'')} := fun h => h1i (hbd _ h)
  replace hpr : ∀ f ∈ localizationAt E mm, ∀ g ∈ localizationAt E mm, f * g ∈ spanIn (localizationAt E mm) {(C.e i : K'')} →
      f ∈ spanIn (localizationAt E mm) {(C.e i : K'')} ∨ g ∈ spanIn (localizationAt E mm) {(C.e i : K'')} :=
    fun f hf g hg h => (hpr f hf g hg (hbd _ h)).imp (hbd' _) (hbd' _)
  let Pe : Ideal (localizationAt E mm) := Submodule.comap (Algebra.linearMap (localizationAt E mm) K'') (Submodule.span (localizationAt E mm) {(C.e i : K'')})
  have hPi : ∀ x : (localizationAt E mm), x ∈ Pe ↔ (x : K'') ∈ spanIn (localizationAt E mm) {(C.e i : K'')} := fun x => Iff.rfl
  have hPip : Pe.IsPrime := by
    refine ⟨fun htop => h1i ?_, fun {x y} hxy => ?_⟩
    · have : (1 : (localizationAt E mm)) ∈ Pe := by rw [htop]; trivial
      exact (hPi 1).1 this
    · rcases hpr x x.2 y y.2 ((hPi _).1 hxy) with h | h
      · exact Or.inl ((hPi x).2 h)
      · exact Or.inr ((hPi y).2 h)
  let Qi : Ideal E := Pe.comap (algebraMap E (localizationAt E mm))
  have hQi : ∀ y : E, y ∈ Qi ↔ (y : K'') ∈ spanIn (localizationAt E mm) {(C.e i : K'')} := fun y => Iff.rfl
  have hQip : Qi.IsPrime := Ideal.comap_isPrime _ _
  let Qh : Ideal E := (Qi.homogeneousCore (weightSubmodule (K' := K') T E)).toIdeal
  have hQhp : Qh.IsPrime := hQip.homogeneousCore
  have hQhQ : Qh ≤ Qi := Ideal.toIdeal_homogeneousCore_le (weightSubmodule (K' := K') T E) Qi
  have hQim : Qi ≤ mm := by
    intro y hy
    by_contra hym
    have hU : IsUnitIn (localizationAt E mm) (y : K'') := by
      by_contra h; exact hym ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp y).2 h)
    apply h1i
    obtain ⟨ρ, hρ, hρe⟩ := mem_spanIn_singleton_iff.1 ((hQi y).1 hy)
    refine mem_spanIn_singleton_iff.2 ⟨ρ * (y : K'')⁻¹, (localizationAt E mm).mul_mem hρ hU.2.2, ?_⟩
    rw [mul_assoc, mul_comm _ (C.e i : K''), ← mul_assoc, ← hρe]
    field_simp [hU.2.1]
  have hdisj : Disjoint (mm.primeCompl : Set E) (Qh : Set E) := by
    rw [Set.disjoint_left]
    intro y hy hyQ
    exact hy (hQim (hQhQ hyQ))
  let Qe : Ideal (localizationAt E mm) := Qh.map (algebraMap E (localizationAt E mm))
  have hQep : Qe.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint mm.primeCompl (localizationAt E mm) Qh hQhp hdisj
  have hQeP : Qe ≤ Pe := Ideal.map_le_iff_le_comap.2 hQhQ
  obtain ⟨a, ha, u, hu, hFe⟩ := exists_eq_isUnitIn_mul_monomial_one_le C hC hFR hF0
  have hFQh : (⟨F, hFE⟩ : E) ∈ Qh := by
    refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨0, hFh⟩ ?_
    rw [hQi]
    refine mem_spanIn_singleton_iff.2 ⟨u * monomial C (a - Pi.single i 1), (localizationAt E mm).mul_mem hu.1 (monomial_mem C hC fun l => by
      simp only [Pi.sub_apply, Pi.single_apply]; split_ifs <;> linarith [ha l]), ?_⟩
    show F = _
    refine hFe.trans ?_
    rw [mul_assoc, ← monomial_single C i, ← monomial_add]
    simp
  have hFQe : (⟨F, hFR⟩ : (localizationAt E mm)) ∈ Qe := Ideal.mem_map_of_mem _ hFQh
  have hnn : ∀ j, 0 ≤ a j := fun j => by linarith [ha j]
  have hprod : (⟨F, hFR⟩ : (localizationAt E mm)) = ⟨u, hu.1⟩ * ∏ j, (⟨C.e j, chartUnits_mem C hC j⟩ : (localizationAt E mm)) ^ (a j).toNat := by
    apply Subtype.ext
    refine hFe.trans ?_
    rw [monomial_eq_prod_pow_of_nonneg C hnn]
    simp
  rw [hprod] at hFQe
  have huQ : (⟨u, hu.1⟩ : (localizationAt E mm)) ∉ Qe := by
    intro h
    have : IsUnit (⟨u, hu.1⟩ : (localizationAt E mm)) := (NormalAffineChart.isUnitIn_iff_isUnit _).1 hu
    exact hQep.ne_top (Ideal.eq_top_of_isUnit_mem _ h this)
  rcases hQep.mem_or_mem hFQe with h | h
  · exact absurd h huQ
  obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQep)).1 h
  have hjQ := hQep.mem_of_pow_mem _ hj
  have hji : j = i := chartUnits_eq_of_mem_spanIn C hC hFR hF0 ((hPi _).1 (hQeP hjQ))
  subst hji
  let Hs : Set K'' := {x | ∃ y : E, (y : K'') = x ∧ SetLike.IsHomogeneousElem (weightSubmodule (K' := K') T E) y ∧ y ∈ Qi}
  have hQe_span : Qe = Ideal.span (algebraMap E (localizationAt E mm) ''
      ((↑) '' ((↑) ⁻¹' (Qi : Set E) : Set (SetLike.homogeneousSubmonoid (weightSubmodule (K' := K') T E))))) := by
    rw [← Ideal.map_span]; rfl
  have heHs : (C.e j : K'') ∈ spanIn (localizationAt E mm) Hs := by
    rw [hQe_span] at hjQ
    have := (spanIn_image_coe (localizationAt E mm) _).symm ▸ (Set.mem_image_of_mem ((↑) : (localizationAt E mm) → K'') hjQ)
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨_, ⟨⟨y, hyh⟩, hyQ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨y, rfl, hyh, hyQ⟩
  have hHs_sub : Hs ⊆ spanIn (localizationAt E mm) {(C.e j : K'')} := by
    rintro _ ⟨y, rfl, -, hyQ⟩; exact (hQi y).1 hyQ
  have hspan : spanIn (localizationAt E mm) Hs = spanIn (localizationAt E mm) {(C.e j : K'')} := by
    unfold spanIn
    congr 1
    apply le_antisymm
    · exact Submodule.span_le.2 hHs_sub
    · exact Submodule.span_le.2 (by rintro _ rfl; exact heHs)
  obtain ⟨t, htH, ht0, htspan⟩ := hB.gen_of_princ (NormalAffineChart.isLocalSubalgebra_localizationAt hp) (Units.ne_zero _) hspan
  obtain ⟨y, rfl, ⟨l, hyl⟩, hyQ⟩ := htH
  refine ⟨y, y.2, ⟨l, hyl⟩, hQim hyQ, isUnitIn_div_of_mem_spanIn_of_mem_spanIn ht0 (Units.ne_zero _) ((hQi y).1 hyQ) ?_⟩
  rw [← htspan, hspan]
  exact Submodule.subset_span rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
