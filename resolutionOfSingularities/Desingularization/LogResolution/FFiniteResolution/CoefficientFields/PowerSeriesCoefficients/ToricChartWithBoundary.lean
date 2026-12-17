import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricModification
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
import Desingularization.LogResolution.ValuationCharts.ValuationHeight
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerDifferentialRank
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_eq_one_of_isUnit {κ : Subfield Ω} {R : Subalgebra κ Ω} (h1 : ∀ f : R, w (f : Ω) ≤ 1) {u : R}
    (hu : IsUnit u) : w (u : Ω) = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have hm : ((v : R) : Ω) * (((v⁻¹ : Rˣ) : R) : Ω) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
  have a := h1 (v : R)
  have b := h1 ((v⁻¹ : Rˣ) : R)
  have := congrArg w hm
  rw [map_mul, map_one] at this
  exact Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization.eq_one_of_mul_eq_one_of_le_one a b this

theorem exists_finset_adjoin_center_eq_of_essFiniteType {κ : Subfield Ω} (R : Subalgebra κ Ω) [IsLocalRing R] [Algebra.EssFiniteType κ R]
    (hdom : ∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) :
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ R) ∧ centerSubalgebra w (Algebra.adjoin κ (G : Set Ω)) = R := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.EssFiniteType κ R).cond
  have hunit : ∀ h : R, w (h : Ω) = 1 → IsUnit h := fun h hh => by
    by_contra hn
    have : h ∈ IsLocalRing.maximalIdeal R := hn
    have := (hdom h).2.1 this
    rw [hh] at this; exact lt_irrefl _ this
  have hmap : (Algebra.adjoin κ (s : Set R)).map R.val = Algebra.adjoin κ ((s.image Subtype.val : Finset Ω) : Set Ω) := by
    rw [AlgHom.map_adjoin]; congr 1; simp
  refine ⟨s.image Subtype.val, fun g hg => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg; exact x.2
  have hle : Algebra.adjoin κ ((s.image Subtype.val : Finset Ω) : Set Ω) ≤ R := by
    rw [← hmap]; rintro _ ⟨a, -, rfl⟩; exact a.2
  ext f; constructor
  · rintro ⟨g, hg, h, hh, h1, rfl⟩
    have hu := hunit ⟨h, hle hh⟩ h1
    have e : ((⟨g, hle hg⟩ : R) * ↑(hu.unit⁻¹) : R) = (g / h : Ω) := by
      have hh0 : h ≠ 0 := by rintro rfl; simp at h1
      rw [Subalgebra.coe_mul, div_eq_mul_inv]; congr 1
      apply eq_inv_of_mul_eq_one_left
      have := congrArg (fun z : R => (z : Ω)) hu.unit.inv_mul
      simp only [Subalgebra.coe_mul, IsUnit.unit_spec, OneMemClass.coe_one] at this
      exact this
    rw [← e]; exact Subtype.property _
  · intro hf
    obtain ⟨⟨a, m⟩, he⟩ := IsLocalization.mk'_surjective
      ((IsUnit.submonoid R).comap (algebraMap (Algebra.adjoin κ (s : Set R)) R)) (⟨f, hf⟩ : R)
    have hm : IsUnit (algebraMap (Algebra.adjoin κ (s : Set R)) R (m : Algebra.adjoin κ (s : Set R))) := m.2
    have hmw : w (((m : Algebra.adjoin κ (s : Set R)) : R) : Ω) = 1 := valuation_eq_one_of_isUnit w (fun f => (hdom f).1) hm
    have key := IsLocalization.mk'_spec' R a m
    refine ⟨((a : R) : Ω), ?_, (((m : Algebra.adjoin κ (s : Set R)) : R) : Ω), ?_, hmw, ?_⟩
    · rw [← hmap]; exact ⟨(a : R), a.2, rfl⟩
    · rw [← hmap]; exact ⟨((m : Algebra.adjoin κ (s : Set R)) : R), (m : Algebra.adjoin κ (s : Set R)).2, rfl⟩
    · have hm0 : (((m : Algebra.adjoin κ (s : Set R)) : R) : Ω) ≠ 0 := by intro h0; rw [h0, map_zero] at hmw; exact zero_ne_one hmw
      rw [eq_div_iff hm0]
      have := congrArg (fun z : R => (z : Ω)) key
      simp only [he] at this
      have h2 : (((m : Algebra.adjoin κ (s : Set R)) : R) : Ω) * f = ((a : R) : Ω) := by simpa using this
      rw [mul_comm]; exact h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization

variable {Ω : Type u} [Field Ω]

theorem exists_add_sum_mul_of_mem_adjoin_union (κ : Subfield Ω) (G : Set Ω) {r' : ℕ} (x' : Fin r' → Ω) {g : Ω}
    (hg : g ∈ Algebra.adjoin κ (G ∪ Set.range x')) :
    ∃ g₀ ∈ Algebra.adjoin κ G, ∃ c : Fin r' → Ω, (∀ j, c j ∈ Algebra.adjoin κ (G ∪ Set.range x')) ∧
      g = g₀ + ∑ j, x' j * c j := by
  classical
  have hsub : Algebra.adjoin κ G ≤ Algebra.adjoin κ (G ∪ Set.range x') := Algebra.adjoin_mono Set.subset_union_left
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact ⟨x, Algebra.subset_adjoin hx, 0, fun _ => zero_mem _, by simp⟩
    · refine ⟨0, zero_mem _, Pi.single j 1, fun k => ?_, ?_⟩
      · by_cases h : k = j
        · subst h; simp
        · simp [h]
      · rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp
  | algebraMap c => exact ⟨algebraMap κ Ω c, Subalgebra.algebraMap_mem _ c, 0, fun _ => zero_mem _, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha, c, hc, rfl⟩ := ihx
    obtain ⟨b, hb, d, hd, rfl⟩ := ihy
    refine ⟨a + b, add_mem ha hb, c + d, fun j => add_mem (hc j) (hd j), ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha, c, hc, rfl⟩ := ihx
    obtain ⟨b, hb, d, hd, rfl⟩ := ihy
    refine ⟨a * b, mul_mem ha hb, fun j => a * d j + c j * (b + ∑ k, x' k * d k), fun j =>
      add_mem (mul_mem (hsub ha) (hd j)) (mul_mem (hc j) hy), ?_⟩
    have key : ∑ j, x' j * (a * d j + c j * (b + ∑ k, x' k * d k)) =
        a * ∑ k, x' k * d k + (∑ j, x' j * c j) * (b + ∑ k, x' k * d k) := by
      calc ∑ j, x' j * (a * d j + c j * (b + ∑ k, x' k * d k))
          = ∑ j, (a * (x' j * d j) + (x' j * c j) * (b + ∑ k, x' k * d k)) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [key]; ring

variable (w : Valuation Ω ℝ≥0)

theorem valuation_sum_mul_lt_one {r' : ℕ} (x' : Fin r' → Ω) (c : Fin r' → Ω) (hx : ∀ j, w (x' j) < 1) (hc : ∀ j, w (c j) ≤ 1) :
    w (∑ j, x' j * c j) < 1 := by
  refine Valuation.map_sum_lt w one_ne_zero fun j _ => ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hc j)) (hx j)

theorem valuation_le_one_of_mem_adjoin (κ : Subfield Ω) (htriv : IsTriviallyValued w κ) (S : Set Ω) (hS : ∀ s ∈ S, w s ≤ 1) :
    ∀ f ∈ Algebra.adjoin κ S, w f ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c =>
    by_cases h : (c : Ω) = 0
    · show w (c : Ω) ≤ 1; rw [h, map_zero]; exact zero_le_one
    · exact (htriv c h).le
  | add x y _ _ hx hy => exact le_trans (w.map_add _ _) (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem exists_mem_centerSubalgebra_valuation_sub_lt_one (κ : Subfield Ω) (G : Set Ω) {r' : ℕ} (x' : Fin r' → Ω) (hx : ∀ j, w (x' j) < 1)
    (h1 : ∀ f ∈ Algebra.adjoin κ (G ∪ Set.range x'), w f ≤ 1) {f : Ω}
    (hf : f ∈ centerSubalgebra w (Algebra.adjoin κ (G ∪ Set.range x'))) :
    ∃ g ∈ centerSubalgebra w (Algebra.adjoin κ G), w (f - g) < 1 := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf
  have hsub : Algebra.adjoin κ G ≤ Algebra.adjoin κ (G ∪ Set.range x') := Algebra.adjoin_mono Set.subset_union_left
  obtain ⟨g₀, hg₀, c, hc, rfl⟩ := exists_add_sum_mul_of_mem_adjoin_union κ G x' hg
  obtain ⟨h₀, hh₀, d, hd, rfl⟩ := exists_add_sum_mul_of_mem_adjoin_union κ G x' hh
  have hS := valuation_sum_mul_lt_one w x' c hx fun j => h1 _ (hc j)
  have hT := valuation_sum_mul_lt_one w x' d hx fun j => h1 _ (hd j)
  have hw0 : w h₀ = 1 := by
    have e : h₀ = (h₀ + ∑ j, x' j * d j) - ∑ j, x' j * d j := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left w (by rw [hw]; exact hT), hw]
  have hh00 : h₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hw0; exact zero_ne_one hw0
  have hh0 : h₀ + ∑ j, x' j * d j ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
  refine ⟨g₀ / h₀, ⟨g₀, hg₀, h₀, hh₀, hw0, rfl⟩, ?_⟩
  have e : (g₀ + ∑ j, x' j * c j) / (h₀ + ∑ j, x' j * d j) - g₀ / h₀ =
      ((∑ j, x' j * c j) * h₀ - g₀ * ∑ j, x' j * d j) / ((h₀ + ∑ j, x' j * d j) * h₀) := by
    field_simp; ring
  rw [e, map_div₀, map_mul, hw, hw0, one_mul, div_one]
  refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
  · rw [map_mul, hw0, mul_one]; exact hS
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (h1 _ (hsub hg₀))) hT

theorem exists_eq_sum_mul_coords_of_valuation_lt_one (κ : Subfield Ω) (G : Set Ω) {r' r₀ c₀ : ℕ} (x' : Fin r' → Ω) (hx : ∀ j, w (x' j) < 1)
    (h1 : ∀ f ∈ Algebra.adjoin κ (G ∪ Set.range x'), w f ≤ 1) (X : Fin r₀ → Ω) (y : Fin c₀ → Ω)
    (hy : ∀ k, y k ∈ centerSubalgebra w (Algebra.adjoin κ G))
    (hm0 : ∀ g ∈ centerSubalgebra w (Algebra.adjoin κ G), w g < 1 → ∃ a : Fin r₀ → Ω, ∃ b : Fin c₀ → Ω,
      (∀ i, a i ∈ centerSubalgebra w (Algebra.adjoin κ G)) ∧ (∀ k, b k ∈ centerSubalgebra w (Algebra.adjoin κ G)) ∧
      g = ∑ i, X i * a i + ∑ k, y k * b k)
    (jX : Fin r₀ → Fin r') (qX : Fin r₀ → Ω) (hqX : ∀ i, qX i ∈ centerSubalgebra w (Algebra.adjoin κ (G ∪ Set.range x')))
    (hX : ∀ i, X i = x' (jX i) * qX i) {f : Ω}
    (hf : f ∈ centerSubalgebra w (Algebra.adjoin κ (G ∪ Set.range x'))) (hfw : w f < 1) :
    ∃ a : Fin r' → Ω, ∃ b : Fin c₀ → Ω, (∀ j, a j ∈ centerSubalgebra w (Algebra.adjoin κ (G ∪ Set.range x'))) ∧
      (∀ k, b k ∈ centerSubalgebra w (Algebra.adjoin κ (G ∪ Set.range x'))) ∧ f = ∑ j, x' j * a j + ∑ k, y k * b k := by
  classical
  set R2 := centerSubalgebra w (Algebra.adjoin κ (G ∪ Set.range x')) with hR2
  have hsub : Algebra.adjoin κ G ≤ Algebra.adjoin κ (G ∪ Set.range x') := Algebra.adjoin_mono Set.subset_union_left
  have hc0 : centerSubalgebra w (Algebra.adjoin κ G) ≤ R2 := fun f hf => by
    obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf; exact ⟨g, hsub hg, h, hsub hh, hw, rfl⟩
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf
  have hh0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
  have hhi : h⁻¹ ∈ R2 := Desingularization.LogResolution.LocalMonomialization.inv_mem_centerSubalgebra (w := w) (Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra (w := w) _ hh) hw
  obtain ⟨g₀, hg₀, c, hc, rfl⟩ := exists_add_sum_mul_of_mem_adjoin_union κ G x' hg
  have hS := valuation_sum_mul_lt_one w x' c hx fun j => h1 _ (hc j)
  have hgw : w (g₀ + ∑ j, x' j * c j) < 1 := by rw [map_div₀, hw, div_one] at hfw; exact hfw
  have hg0w : w g₀ < 1 := by
    have e : g₀ = (g₀ + ∑ j, x' j * c j) - ∑ j, x' j * c j := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hgw hS)
  obtain ⟨a, b, ha, hb, hab⟩ := hm0 g₀ (Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra (w := w) _ hg₀) hg0w
  refine ⟨fun j => (c j + ∑ i ∈ Finset.univ.filter (fun i => jX i = j), qX i * a i) * h⁻¹,
    fun k => b k * h⁻¹, fun j => mul_mem (add_mem (Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra (w := w) _ (hc j))
      (sum_mem fun i _ => mul_mem (hqX i) (hc0 (ha i)))) hhi, fun k => mul_mem (hc0 (hb k)) hhi, ?_⟩
  have hXs : ∑ i, X i * a i = ∑ j, x' j * ∑ i ∈ Finset.univ.filter (fun i => jX i = j), qX i * a i := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ jX (fun i => X i * a i)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [hX i, (Finset.mem_filter.1 hi).2]; ring
  rw [hab, hXs, div_eq_mul_inv]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ j, x' j * (c j * h⁻¹) = x' j * c j * h⁻¹ := fun j => by ring
  simp only [← mul_assoc]
  ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra

theorem isPBasis_residue_map_of_isLocalHom (p : ℕ) {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (φ : R →+* S) [IsLocalHom φ] (hs : ∀ f : S, ∃ g : R, f - φ g ∈ IsLocalRing.maximalIdeal S)
    {s : ℕ} (W : Fin s → R) (hW : ThickLocalUniformization.IsPBasis p (IsLocalRing.residue R ∘ W)) :
    ThickLocalUniformization.IsPBasis p (IsLocalRing.residue S ∘ (φ ∘ W)) := by
  set ψ := IsLocalRing.ResidueField.map φ with hψ
  have hψs : Function.Surjective ψ := by
    intro f
    obtain ⟨F, rfl⟩ := IsLocalRing.residue_surjective f
    obtain ⟨g, hg⟩ := hs F
    refine ⟨IsLocalRing.residue R g, ?_⟩
    rw [hψ, IsLocalRing.ResidueField.map_residue]
    show Ideal.Quotient.mk _ (φ g) = Ideal.Quotient.mk _ F
    exact Ideal.Quotient.eq.2 (by rw [← neg_sub]; exact neg_mem hg)
  have hcomp : ∀ i, (IsLocalRing.residue S ∘ (φ ∘ W)) i = ψ ((IsLocalRing.residue R ∘ W) i) := fun i => by
    simp only [Function.comp_apply, hψ, IsLocalRing.ResidueField.map_residue]
  intro f
  obtain ⟨f0, rfl⟩ := hψs f
  obtain ⟨a, ha, huniq⟩ := hW f0
  refine ⟨fun I => ψ (a I), ?_, ?_⟩
  · show ψ f0 = _
    rw [ha, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod, map_pow]
    simp only [map_pow, hcomp]
  · intro a' ha'
    choose b hb using fun I => hψs (a' I)
    have e : f0 = ∑ I, (∏ i, (IsLocalRing.residue R ∘ W) i ^ (I i : ℕ)) * b I ^ p := by
      apply ψ.injective
      rw [ha', map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_prod, map_pow, hb]
      simp only [map_pow, hcomp]
    have := huniq b e
    funext I; rw [← hb I, this]

variable {Ω : Type u} [Field Ω]

theorem sum_exponent_mul_eq_ite_of_multiplicativelyIndependentValues {r r' : ℕ} (X : Fin r → Ω) (x' : Fin r' → Ω) (A : Fin r → Fin r' → ℕ) (B : Fin r' → Fin r → ℤ)
    (w : Valuation Ω ℝ≥0) (hXI : Desingularization.MultiplicativelyIndependentValues w X) (hA : ∀ i, X i = ∏ j, x' j ^ A i j)
    (hB : ∀ j, x' j = ∏ i, X i ^ B j i) : ∀ i k, ∑ j, (A i j : ℤ) * B j k = if i = k then 1 else 0 := by
  classical
  intro i k
  have hX0 : ∀ k, X k ≠ 0 := fun k => by simpa using hXI.1 k
  have h1 : X i = ∏ k, X k ^ (∑ j, (A i j : ℤ) * B j k) := by
    calc X i = ∏ j, ∏ k, X k ^ ((A i j : ℤ) * B j k) := by
          rw [hA i]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hB j, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
      _ = ∏ k, ∏ j, X k ^ ((A i j : ℤ) * B j k) := Finset.prod_comm
      _ = ∏ k, X k ^ (∑ j, (A i j : ℤ) * B j k) :=
          Finset.prod_congr rfl fun k _ => ToricMonomialChange.prod_zpow_eq_zpow_sum _ _ (hX0 k) _
  let a : Fin r → ℤ := fun k => ∑ j, (A i j : ℤ) * B j k - if i = k then 1 else 0
  have ha : a = 0 := by
    refine hXI.2 a ?_
    have hprod : ∏ k, X k ^ a k = 1 := by
      have : ∏ k, X k ^ a k = (∏ k, X k ^ (∑ j, (A i j : ℤ) * B j k)) * (X i)⁻¹ := by
        simp only [a, zpow_sub₀ (hX0 _), div_eq_mul_inv, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_inv_distrib, Finset.prod_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp
      rw [this, ← h1, mul_inv_cancel₀ (hX0 i)]
    have := congrArg w hprod
    rw [map_prod, map_one] at this
    simpa [map_zpow₀] using this
  have := congrFun ha k
  simp only [a, Pi.zero_apply] at this
  omega

theorem eq_of_matrix_mul_eq_one {r r' : ℕ} (A : Fin r → Fin r' → ℕ) (B : Fin r' → Fin r → ℤ)
    (hab : ∀ i k, ∑ j, (A i j : ℤ) * B j k = if i = k then 1 else 0)
    (hba : ∀ j k, ∑ i, B j i * (A i k : ℤ) = if j = k then 1 else 0) : r' = r := by
  have h1 : ∑ i : Fin r, ∑ j, (A i j : ℤ) * B j i = r := by simp [hab]
  have h2 : ∑ j : Fin r', ∑ i, B j i * (A i j : ℤ) = r' := by simp [hba]
  have : ∑ i : Fin r, ∑ j, (A i j : ℤ) * B j i = ∑ j : Fin r', ∑ i, B j i * (A i j : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  omega

theorem exists_pos_exponent_of_valuation_lt_one {r r' : ℕ} (X : Fin r → Ω) (x' : Fin r' → Ω) (A : Fin r → Fin r' → ℕ)
    (hA : ∀ i, X i = ∏ j, x' j ^ A i j) (w : Valuation Ω ℝ≥0) (hlt : ∀ i, w (X i) < 1) (i : Fin r) :
    ∃ j, 0 < A i j := by
  by_contra h
  push_neg at h
  have h1 : X i = 1 := by
    rw [hA i]; exact Finset.prod_eq_one fun j _ => by rw [Nat.le_zero.1 (h j), pow_zero]
  have h2 := hlt i
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem prod_pow_eq_mul_prod_pow_of_pos {r' : ℕ} (x' : Fin r' → Ω) (a : Fin r' → ℕ) (j : Fin r') (hj : 0 < a j) :
    ∏ k, x' k ^ a k = x' j * (x' j ^ (a j - 1) * ∏ k ∈ Finset.univ.erase j, x' k ^ a k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization

theorem isFractionRing_of_forall_eq_div {k L : Type u} [Field k] [Field L] [Algebra k L] {S : Subalgebra k L}
    (hS : ∀ f : L, ∃ g ∈ S, ∃ h ∈ S, h ≠ 0 ∧ f = g / h) : IsFractionRing S L := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · have hy : (y : S) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    refine IsUnit.mk0 _ ?_
    intro h0; apply hy; exact Subtype.ext h0
  · obtain ⟨g, hg, h, hh, h0, rfl⟩ := hS z
    have hh0 : (⟨h, hh⟩ : S) ∈ nonZeroDivisors S :=
      mem_nonZeroDivisors_of_ne_zero fun e => h0 (congrArg Subtype.val e)
    refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh0⟩), ?_⟩
    change g / h * h = g
    rw [div_mul_cancel₀ _ h0]
  · have : x = y := Subtype.ext hxy
    rw [this]

theorem ringKrullDim_centerSubalgebra_eq_of_valuation_sub_lt_one {k L : Type u} [Field k] [Field L] [Algebra k L] (v : Valuation L ℝ≥0)
    (A B : Subalgebra k L) (hAB : A ≤ B) (hB1 : ∀ f ∈ B, v f ≤ 1) (hAfg : A.FG) (hBfg : B.FG)
    (hfrac : ∀ f : L, ∃ g ∈ A, ∃ h ∈ A, h ≠ 0 ∧ f = g / h)
    (hsurj : ∀ g ∈ B, ∃ g₀ ∈ A, v (g - g₀) < 1) :
    ringKrullDim (centerSubalgebra v B) = ringKrullDim (centerSubalgebra v A) := by
  have hA1 : ∀ f ∈ A, v f ≤ 1 := fun f hf => hB1 f (hAB hf)
  have key : ∀ (C : Subalgebra k L) (hC : ∀ f ∈ C, v f ≤ 1),
      ringKrullDim (centerSubalgebra v C) = ((centerIdeal (w := v) C hC).height : WithBot ℕ∞) := by
    intro C hC
    let f : Localization.AtPrime (centerIdeal (w := v) C hC) →+* centerSubalgebra v C :=
      (liftLocalizationAtCenterIdeal (w := v) C hC).codRestrict (centerSubalgebra v C) (fun y => centerLocalizationLift_mem_centerSubalgebra y)
    have hbij : Function.Bijective f := by
      refine ⟨fun a b hab => centerLocalizationLift_injective (congrArg Subtype.val hab), fun y => ?_⟩
      obtain ⟨z, hz⟩ := exists_centerLocalizationLift_eq (hA := hC) y.2
      exact ⟨z, Subtype.ext hz⟩
    rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective f hbij),
      IsLocalization.AtPrime.ringKrullDim_eq_height (centerIdeal (w := v) C hC) (Localization.AtPrime (centerIdeal (w := v) C hC))]
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hBfg
  have hfA : IsFractionRing A L := isFractionRing_of_forall_eq_div hfrac
  have hfB : IsFractionRing B L := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, h0, rfl⟩ := hfrac f
    exact ⟨g, hAB hg, h, hAB hh, h0, rfl⟩
  obtain ⟨s, -, hs⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  have hnA : Algebra.trdeg k (FractionRing A) = s := by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hs]
  have hnB : Algebra.trdeg k (FractionRing B) = s := by
    rw [← hnA, ((FractionRing.algEquiv B L).restrictScalars k).trdeg_eq,
      ((FractionRing.algEquiv A L).restrictScalars k).trdeg_eq]
  obtain ⟨hA', dA, hhA, hdA, hsA⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dimensionFormula k A s hnA (centerIdeal (w := v) A hA1) inferInstance
  obtain ⟨hB', dB, hhB, hdB, hsB⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dimensionFormula k B s hnB (centerIdeal (w := v) B hB1) inferInstance
  let ι : (A ⧸ centerIdeal (w := v) A hA1) →ₐ[k] (B ⧸ centerIdeal (w := v) B hB1) :=
    Ideal.quotientMapₐ (centerIdeal (w := v) B hB1) (Subalgebra.inclusion hAB) (fun a ha => ha)
  have hinj : Function.Injective ι := by
    intro a b hab
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : Ideal.Quotient.mk (centerIdeal (w := v) B hB1) (Subalgebra.inclusion hAB a') =
        Ideal.Quotient.mk (centerIdeal (w := v) B hB1) (Subalgebra.inclusion hAB b') := hab
    have h2 := Ideal.Quotient.eq.1 h1
    exact Ideal.Quotient.eq.2 h2
  have hsur : Function.Surjective ι := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g₀, hg₀, hw⟩ := hsurj g g.2
    refine ⟨Ideal.Quotient.mk _ ⟨g₀, hg₀⟩, ?_⟩
    show Ideal.Quotient.mk (centerIdeal (w := v) B hB1) (Subalgebra.inclusion hAB ⟨g₀, hg₀⟩) = _
    refine Ideal.Quotient.eq.2 ?_
    show v (g₀ - (g : L)) < 1
    rw [Valuation.map_sub_swap]; exact hw
  have hd : dA = dB := by
    have e := (AlgEquiv.ofBijective ι ⟨hinj, hsur⟩).trdeg_eq
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing] at hdA hdB
    have : (dA : Cardinal) = dB := by rw [← hdA, ← hdB, e]
    exact_mod_cast this
  rw [key B hB1, key A hA1, hhA, hhB]
  have : hA' = hB' := by omega
  rw [this]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra

theorem exists_ringHom_valuation_sub_lt_one {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (κ₀ κ'' : Subfield Ω) (htriv : IsTriviallyValued w κ'')
    (h : ∀ a : κ₀, ∃ b : κ'', w ((a : Ω) - b) < 1) :
    ∃ j : κ₀ →+* κ'', ∀ a : κ₀, w ((a : Ω) - (j a : Ω)) < 1 := by
  choose f hf using h
  have U : ∀ (a : Ω) (b b' : κ''), w (a - b) < 1 → w (a - b') < 1 → b = b' := by
    intro a b b' h1 h2
    by_contra hne
    have hne' : ((b - b' : κ'') : Ω) ≠ 0 := by
      intro h0; apply hne; exact sub_eq_zero.1 (Subtype.ext h0)
    have h3 := htriv (b - b') hne'
    have h4 : w ((b : Ω) - b') < 1 := by
      have e : (b : Ω) - b' = (a - b') - (a - b) := by ring
      rw [e]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt h2 h1)
    push_cast at h3
    rw [h3] at h4; exact lt_irrefl _ h4
  have hb1 : ∀ b : κ'', w (b : Ω) ≤ 1 := fun b => by
    by_cases hb : (b : Ω) = 0
    · rw [hb, map_zero]; exact zero_le_one
    · exact (htriv b hb).le
  have ha1 : ∀ a : κ₀, w (a : Ω) ≤ 1 := fun a => by
    have e : (a : Ω) = (f a : Ω) + ((a : Ω) - f a) := by ring
    rw [e]; exact le_trans (w.map_add _ _) (max_le (hb1 _) (hf a).le)
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · exact U 1 _ _ (hf 1) (by simp)
  · intro a b
    refine U ((a * b : κ₀) : Ω) _ _ (hf (a * b)) ?_
    push_cast
    have e : (a : Ω) * b - f a * f b = (a : Ω) * (b - f b) + (f b : Ω) * (a - f a) := by ring
    rw [e]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (ha1 a)) (hf b)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hb1 _)) (hf a)
  · exact U 0 _ _ (hf 0) (by simp)
  · intro a b
    refine U ((a + b : κ₀) : Ω) _ _ (hf (a + b)) ?_
    push_cast
    have e : (a : Ω) + b - (f a + f b) = ((a : Ω) - f a) + (b - f b) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt (hf a) (hf b))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra
