import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

noncomputable abbrev splitMonomial {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma splitMonomial_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : splitMonomial (a + b) = splitMonomial a + splitMonomial b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma splitMonomial_zero {α β : Type} : splitMonomial (0 : (α ⊕ β) →₀ ℕ) = 0 :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_zero

lemma eq_zero_iff_splitMonomial_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) : d = 0 ↔ (splitMonomial d).1 = 0 ∧ (splitMonomial d).2 = 0 := by
  constructor
  · rintro rfl
    rw [splitMonomial_zero]
    exact ⟨rfl, rfl⟩
  · intro h
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitMonomial d = splitMonomial 0
    rw [splitMonomial_zero]
    exact Prod.ext h.1 h.2

lemma splitMonomial_sumFinsuppEquivProdFinsupp_symm {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) :
    splitMonomial (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_antidiagonal_splitMonomial {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).1,
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((splitMonomial p.1).1, (splitMonomial p.2).1), ((splitMonomial p.1).2, (splitMonomial p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := splitMonomial_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitMonomial _ = splitMonomial d
    rw [splitMonomial_add, splitMonomial_sumFinsuppEquivProdFinsupp_symm, splitMonomial_sumFinsuppEquivProdFinsupp_symm]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def coeffMapSum (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    MvPowerSeries (σ ⊕ σ') K :=
  fun d => coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F))

lemma coeff_msF (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffMapSum φ F) = coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F)) := rfl

lemma msF_mul (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    coeffMapSum φ (F * G) = coeffMapSum φ F * coeffMapSum φ G := by
  classical
  ext d
  rw [coeff_msF, coeff_mul, coeff_mul,
    sum_antidiagonal_eq_sum_antidiagonal_splitMonomial d (fun a b => coeff a (coeffMapSum φ F) * coeff b (coeffMapSum φ G)),
    map_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_msF, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

lemma msF_one (φ : K →+* MvPowerSeries σ K) : coeffMapSum φ (1 : MvPowerSeries σ' K) = 1 := by
  classical
  ext d
  rw [coeff_msF, coeff_one, coeff_one]
  by_cases h2 : (splitMonomial d).2 = 0
  · rw [if_pos h2, map_one, coeff_one]
    have : d = 0 ↔ (splitMonomial d).1 = 0 := by rw [eq_zero_iff_splitMonomial_eq_zero, h2]; simp
    by_cases h1 : (splitMonomial d).1 = 0
    · rw [if_pos h1, if_pos (this.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.1 h))]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    intro h
    exact h2 ((eq_zero_iff_splitMonomial_eq_zero d).1 h).2

lemma msF_add (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    coeffMapSum φ (F + G) = coeffMapSum φ F + coeffMapSum φ G := by
  ext d
  simp [coeff_msF]

noncomputable def coeffMapSumRingHom (φ : K →+* MvPowerSeries σ K) :
    MvPowerSeries σ' K →+* MvPowerSeries (σ ⊕ σ') K where
  toFun := coeffMapSum φ
  map_one' := msF_one φ
  map_mul' := msF_mul φ
  map_zero' := by ext d; simp [coeff_msF]
  map_add' := msF_add φ

lemma coeff_coeffMapSumRingHom (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffMapSumRingHom φ F) = coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F)) := rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
