import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.Torification.DeformationCommutesWithBall
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

noncomputable abbrev sumExponentSplit {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma sumExponentSplit_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : sumExponentSplit (a + b) = sumExponentSplit a + sumExponentSplit b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma sumExponentSplit_zero {α β : Type} : sumExponentSplit (0 : (α ⊕ β) →₀ ℕ) = 0 :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_zero

lemma eq_zero_iff_sumExponentSplit_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) : d = 0 ↔ (sumExponentSplit d).1 = 0 ∧ (sumExponentSplit d).2 = 0 := by
  constructor
  · rintro rfl; rw [sumExponentSplit_zero]; exact ⟨rfl, rfl⟩
  · intro h
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show sumExponentSplit d = sumExponentSplit 0
    rw [sumExponentSplit_zero]; exact Prod.ext h.1 h.2

lemma sumExponentSplit_sumFinsuppEquivProdFinsupp_symm {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) :
    sumExponentSplit (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_antidiagonal_sumExponentSplit {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (sumExponentSplit d).1,
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (sumExponentSplit d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((sumExponentSplit p.1).1, (sumExponentSplit p.2).1), ((sumExponentSplit p.1).2, (sumExponentSplit p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := sumExponentSplit_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show sumExponentSplit _ = sumExponentSplit d
    rw [sumExponentSplit_add, sumExponentSplit_sumFinsuppEquivProdFinsupp_symm, sumExponentSplit_sumFinsuppEquivProdFinsupp_symm]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def mapCoeffsSum (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    MvPowerSeries (σ ⊕ σ') K :=
  fun d => coeff (sumExponentSplit d).1 (φ (coeff (sumExponentSplit d).2 F))

lemma coeff_mapCoeffsSum (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsSum φ F) = coeff (sumExponentSplit d).1 (φ (coeff (sumExponentSplit d).2 F)) := rfl

lemma mapCoeffsSum_mul (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    mapCoeffsSum φ (F * G) = mapCoeffsSum φ F * mapCoeffsSum φ G := by
  classical
  ext d
  rw [coeff_mapCoeffsSum, coeff_mul, coeff_mul,
    sum_antidiagonal_eq_sum_antidiagonal_sumExponentSplit d (fun a b => coeff a (mapCoeffsSum φ F) * coeff b (mapCoeffsSum φ G)),
    map_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_mapCoeffsSum, sumExponentSplit_sumFinsuppEquivProdFinsupp_symm]

lemma mapCoeffsSum_one (φ : K →+* MvPowerSeries σ K) : mapCoeffsSum φ (1 : MvPowerSeries σ' K) = 1 := by
  classical
  ext d
  rw [coeff_mapCoeffsSum, coeff_one, coeff_one]
  by_cases h2 : (sumExponentSplit d).2 = 0
  · rw [if_pos h2, map_one, coeff_one]
    have : d = 0 ↔ (sumExponentSplit d).1 = 0 := by rw [eq_zero_iff_sumExponentSplit_eq_zero, h2]; simp
    by_cases h1 : (sumExponentSplit d).1 = 0
    · rw [if_pos h1, if_pos (this.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.1 h))]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    intro h; exact h2 ((eq_zero_iff_sumExponentSplit_eq_zero d).1 h).2

lemma mapCoeffsSum_add (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    mapCoeffsSum φ (F + G) = mapCoeffsSum φ F + mapCoeffsSum φ G := by
  ext d; simp [coeff_mapCoeffsSum]

noncomputable def mapCoeffsSumRingHom (φ : K →+* MvPowerSeries σ K) :
    MvPowerSeries σ' K →+* MvPowerSeries (σ ⊕ σ') K where
  toFun := mapCoeffsSum φ
  map_one' := mapCoeffsSum_one φ
  map_mul' := mapCoeffsSum_mul φ
  map_zero' := by ext d; simp [coeff_mapCoeffsSum]
  map_add' := mapCoeffsSum_add φ

lemma coeff_mapCoeffsSumRingHom (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsSumRingHom φ F) = coeff (sumExponentSplit d).1 (φ (coeff (sumExponentSplit d).2 F)) := rfl

end
end Desingularization.LogResolution.Torification.DeformationCommutesWithBall
