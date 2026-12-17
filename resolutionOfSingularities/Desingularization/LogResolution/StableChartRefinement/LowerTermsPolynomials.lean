import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.StableChartRefinement.DominatedChartInclusions
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

def familyPairIndex (n nA : ℕ) (t : Fin n) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.natAdd 1 t))
def familyInversePairIndex (n nA : ℕ) (t : Fin n) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.natAdd (1 + n) t)

theorem nearLowerTerms_familyPairIndex (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) : nearLowerTerms (nA := nA) TH (familyPairIndex n nA t) = familyLowerTerms TH t := by
  simp [nearLowerTerms, familyPairIndex, Fin.append_left, Fin.append_right]
theorem nearLowerTerms_familyInversePairIndex (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) : nearLowerTerms (nA := nA) TH (familyInversePairIndex n nA t) = familyLowerTerms TH t := by
  simp [nearLowerTerms, familyInversePairIndex, Fin.append_left, Fin.append_right]

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

noncomputable def coeffInRing (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) : S.𝒜.R (D.j 5) :=
  Classical.choose (D.ψR t l jj i)

theorem coe_coeffInRing (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) :
    (((D.coeffInRing t l jj i : S.𝒜.R (D.j 5)) : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i :=
  Classical.choose_spec (D.ψR t l jj i)

noncomputable def lowerTerms (t : Fin n) (l : Fin e) : MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (D.j 5))) :=
  ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
    (C (C (D.coeffInRing t l (Sum.inl j) i) * X (Fin.castAdd e j) ^ (p ^ i)) +
      if j = l ∧ i = TH.D then 0 else C (C (D.coeffInRing t l (Sum.inr j) i)) * X j ^ (p ^ i))

theorem inclusion_coeffInRing (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) :
    Subring.inclusion (S.𝒜.R_le (D.j 5)) (D.coeffInRing t l jj i) = coeffInteger TH t l jj i :=
  Subtype.ext (Subtype.ext (D.coe_coeffInRing t l jj i))

theorem map_map_lowerTerms (t : Fin n) (l : Fin e) :
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (D.j 5)))) (D.lowerTerms t l) = familyLowerTerms TH t l := by
  simp only [lowerTerms, familyLowerTerms, RingHom.map_finsetSum, RingHom.map_add, map_mul, map_pow, map_C, map_X, inclusion_coeffInRing, apply_ite, map_zero]

theorem map_map_inclusion_injective : Function.Injective (MvPolynomial.map (σ := Fin e)
    (MvPolynomial.map (σ := Fin (e + e)) (Subring.inclusion (S.𝒜.R_le (D.j 5))))) :=
  MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (Subring.inclusion_injective _))

theorem lowerTermsPoly_familyPairIndex (t : Fin n) (l : Fin e) : D.Lo' (familyPairIndex n nA t) l = D.lowerTerms t l :=
  D.map_map_inclusion_injective (by rw [D.hLo, nearLowerTerms_familyPairIndex, D.map_map_lowerTerms])
theorem lowerTermsPoly_familyInversePairIndex (t : Fin n) (l : Fin e) : D.Lo' (familyInversePairIndex n nA t) l = D.lowerTerms t l :=
  D.map_map_inclusion_injective (by rw [D.hLo, nearLowerTerms_familyInversePairIndex, D.map_map_lowerTerms])

theorem sum_sum_range_eq_add_ite {M : Type*} [AddCommMonoid M] (B : Fin e → ℕ → M) (l : Fin e) (Dd : ℕ) :
    ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), B j i =
      B l Dd + ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), (if j = l ∧ i = Dd then 0 else B j i) := by
  have h1 : ∀ j i, B j i = (if j = l ∧ i = Dd then B j i else 0) + (if j = l ∧ i = Dd then 0 else B j i) := by
    intro j i; split_ifs <;> simp
  have h2 : ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), (if j = l ∧ i = Dd then B j i else 0) = B l Dd := by
    simp only [ite_and]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single Dd]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; simp at h
    · intro j _ hj; simp [hj]
    · intro h; simp at h
  conv_lhs => rw [show (∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), B j i) =
    ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), ((if j = l ∧ i = Dd then B j i else 0) +
      (if j = l ∧ i = Dd then 0 else B j i)) from by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h1 j i]
  rw [← h2]
  simp only [Finset.sum_add_distrib]

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower
