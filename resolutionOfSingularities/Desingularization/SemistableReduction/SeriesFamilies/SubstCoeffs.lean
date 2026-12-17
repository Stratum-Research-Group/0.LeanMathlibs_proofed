import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

noncomputable abbrev splitExponent {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma splitExponent_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : splitExponent (a + b) = splitExponent a + splitExponent b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma splitExponent_zero {α β : Type} : splitExponent (0 : (α ⊕ β) →₀ ℕ) = 0 :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_zero

lemma eq_zero_iff_splitExponent {α β : Type} (d : (α ⊕ β) →₀ ℕ) : d = 0 ↔ (splitExponent d).1 = 0 ∧ (splitExponent d).2 = 0 := by
  constructor
  · rintro rfl; rw [splitExponent_zero]; exact ⟨rfl, rfl⟩
  · intro h
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitExponent d = splitExponent 0
    rw [splitExponent_zero]; exact Prod.ext h.1 h.2

lemma splitExponent_sumFinsuppEquivProdFinsupp_symm {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) :
    splitExponent (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_antidiagonal_splitExponent {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitExponent d).1,
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (splitExponent d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((splitExponent p.1).1, (splitExponent p.2).1), ((splitExponent p.1).2, (splitExponent p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := splitExponent_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitExponent _ = splitExponent d
    rw [splitExponent_add, splitExponent_sumFinsuppEquivProdFinsupp_symm, splitExponent_sumFinsuppEquivProdFinsupp_symm]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def substCoeffsFun (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    MvPowerSeries (σ ⊕ σ') K :=
  fun d => coeff (splitExponent d).1 (φ (coeff (splitExponent d).2 F))

lemma coeff_substCoeffsFun (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (substCoeffsFun φ F) = coeff (splitExponent d).1 (φ (coeff (splitExponent d).2 F)) := rfl

lemma substCoeffsFun_mul (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    substCoeffsFun φ (F * G) = substCoeffsFun φ F * substCoeffsFun φ G := by
  classical
  ext d
  rw [coeff_substCoeffsFun, coeff_mul, coeff_mul,
    sum_antidiagonal_eq_sum_antidiagonal_splitExponent d (fun a b => coeff a (substCoeffsFun φ F) * coeff b (substCoeffsFun φ G)),
    map_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_substCoeffsFun, splitExponent_sumFinsuppEquivProdFinsupp_symm]

lemma substCoeffsFun_one (φ : K →+* MvPowerSeries σ K) : substCoeffsFun φ (1 : MvPowerSeries σ' K) = 1 := by
  classical
  ext d
  rw [coeff_substCoeffsFun, coeff_one, coeff_one]
  by_cases h2 : (splitExponent d).2 = 0
  · rw [if_pos h2, map_one, coeff_one]
    have : d = 0 ↔ (splitExponent d).1 = 0 := by rw [eq_zero_iff_splitExponent, h2]; simp
    by_cases h1 : (splitExponent d).1 = 0
    · rw [if_pos h1, if_pos (this.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.1 h))]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    intro h; exact h2 ((eq_zero_iff_splitExponent d).1 h).2

lemma substCoeffsFun_add (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    substCoeffsFun φ (F + G) = substCoeffsFun φ F + substCoeffsFun φ G := by
  ext d; simp [coeff_substCoeffsFun]

noncomputable def substCoeffs (φ : K →+* MvPowerSeries σ K) :
    MvPowerSeries σ' K →+* MvPowerSeries (σ ⊕ σ') K where
  toFun := substCoeffsFun φ
  map_one' := substCoeffsFun_one φ
  map_mul' := substCoeffsFun_mul φ
  map_zero' := by ext d; simp [coeff_substCoeffsFun]
  map_add' := substCoeffsFun_add φ

lemma coeff_substCoeffs (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (substCoeffs φ F) = coeff (splitExponent d).1 (φ (coeff (splitExponent d).2 F)) := rfl

end
end Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes
