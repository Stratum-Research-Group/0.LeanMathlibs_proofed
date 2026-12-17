import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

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

lemma splitExponent_symm_apply {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) : splitExponent (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_splitExponent {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β] (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitExponent d).1, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (splitExponent d).2,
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
    rw [splitExponent_add, splitExponent_symm_apply, splitExponent_symm_apply]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def mapCoeffsSumFun (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) : MvPowerSeries (σ ⊕ σ') K :=
  fun d => coeff (splitExponent d).1 (φ (coeff (splitExponent d).2 F))

lemma coeff_mapCoeffsSumFun (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsSumFun φ F) = coeff (splitExponent d).1 (φ (coeff (splitExponent d).2 F)) := rfl

lemma mapCoeffsSumFun_mul (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    mapCoeffsSumFun φ (F * G) = mapCoeffsSumFun φ F * mapCoeffsSumFun φ G := by
  classical
  ext d
  rw [coeff_mapCoeffsSumFun, coeff_mul, coeff_mul, sum_antidiagonal_splitExponent d (fun a b => coeff a (mapCoeffsSumFun φ F) * coeff b (mapCoeffsSumFun φ G)),
    map_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_mapCoeffsSumFun, splitExponent_symm_apply]

lemma mapCoeffsSumFun_one (φ : K →+* MvPowerSeries σ K) : mapCoeffsSumFun φ (1 : MvPowerSeries σ' K) = 1 := by
  classical
  ext d
  rw [coeff_mapCoeffsSumFun, coeff_one, coeff_one]
  by_cases h2 : (splitExponent d).2 = 0
  · rw [if_pos h2, map_one, coeff_one]
    have : d = 0 ↔ (splitExponent d).1 = 0 := by rw [eq_zero_iff_splitExponent, h2]; simp
    by_cases h1 : (splitExponent d).1 = 0
    · rw [if_pos h1, if_pos (this.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.1 h))]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    intro h; exact h2 ((eq_zero_iff_splitExponent d).1 h).2

lemma mapCoeffsSumFun_add (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    mapCoeffsSumFun φ (F + G) = mapCoeffsSumFun φ F + mapCoeffsSumFun φ G := by
  ext d; simp [coeff_mapCoeffsSumFun]

noncomputable def mapCoeffsSum (φ : K →+* MvPowerSeries σ K) : MvPowerSeries σ' K →+* MvPowerSeries (σ ⊕ σ') K where
  toFun := mapCoeffsSumFun φ
  map_one' := mapCoeffsSumFun_one φ
  map_mul' := mapCoeffsSumFun_mul φ
  map_zero' := by ext d; simp [coeff_mapCoeffsSumFun]
  map_add' := mapCoeffsSumFun_add φ

lemma coeff_mapCoeffsSum (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (mapCoeffsSum φ F) = coeff (splitExponent d).1 (φ (coeff (splitExponent d).2 F)) := rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall
