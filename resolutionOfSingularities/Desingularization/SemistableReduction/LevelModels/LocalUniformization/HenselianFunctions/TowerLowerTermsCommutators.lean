import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerRefinement
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

def nearIndexCommute (n nA : ℕ) (t : Fin n) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.natAdd 1 t))
def nearIndexCommutator (n nA : ℕ) (t : Fin n) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.natAdd (1 + n) t)

theorem nearLowerTerms_nearIndexCommute (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) : nearLowerTerms (nA := nA) TH (nearIndexCommute n nA t) = psiLowerTerms TH t := by
  simp [nearLowerTerms, nearIndexCommute, Fin.append_left, Fin.append_right]
theorem nearLowerTerms_nearIndexCommutator (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (t : Fin n) : nearLowerTerms (nA := nA) TH (nearIndexCommutator n nA t) = psiLowerTerms TH t := by
  simp [nearLowerTerms, nearIndexCommutator, Fin.append_left, Fin.append_right]

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

noncomputable def psiCoeff (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) : S.𝒜.R (D.j 5) :=
  Classical.choose (D.ψR t l jj i)

theorem coe_psiCoeff (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) :
    (((D.psiCoeff t l jj i : S.𝒜.R (D.j 5)) : adjoinParams K a) : Ω) = (TH.ψ t l jj).coeff i :=
  Classical.choose_spec (D.ψR t l jj i)

noncomputable def psiLowerTermsOverChart (t : Fin n) (l : Fin e) : MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (D.j 5))) :=
  ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
    (C (C (D.psiCoeff t l (Sum.inl j) i) * X (Fin.castAdd e j) ^ (p ^ i)) +
      if j = l ∧ i = TH.D then 0 else C (C (D.psiCoeff t l (Sum.inr j) i)) * X j ^ (p ^ i))

theorem inclusion_psiCoeff (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) :
    Subring.inclusion (S.𝒜.R_le (D.j 5)) (D.psiCoeff t l jj i) = psiCoeffInteger TH t l jj i :=
  Subtype.ext (Subtype.ext (D.coe_psiCoeff t l jj i))

theorem map_psiLowerTermsOverChart (t : Fin n) (l : Fin e) :
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (D.j 5)))) (D.psiLowerTermsOverChart t l) = psiLowerTerms TH t l := by
  simp only [psiLowerTermsOverChart, psiLowerTerms, RingHom.map_finsetSum, RingHom.map_add, map_mul, map_pow, map_C, map_X, inclusion_psiCoeff, apply_ite, map_zero]

theorem map_map_inclusion_injective : Function.Injective (MvPolynomial.map (σ := Fin e)
    (MvPolynomial.map (σ := Fin (e + e)) (Subring.inclusion (S.𝒜.R_le (D.j 5))))) :=
  MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (Subring.inclusion_injective _))

theorem lowerOrderPolys_nearIndexCommute (t : Fin n) (l : Fin e) : D.Lo' (nearIndexCommute n nA t) l = D.psiLowerTermsOverChart t l :=
  D.map_map_inclusion_injective (by rw [D.hLo, nearLowerTerms_nearIndexCommute, D.map_psiLowerTermsOverChart])
theorem lowerOrderPolys_nearIndexCommutator (t : Fin n) (l : Fin e) : D.Lo' (nearIndexCommutator n nA t) l = D.psiLowerTermsOverChart t l :=
  D.map_map_inclusion_injective (by rw [D.hLo, nearLowerTerms_nearIndexCommutator, D.map_psiLowerTermsOverChart])

theorem sum_sum_eq_add_sum_ite {M : Type*} [AddCommMonoid M] (B : Fin e → ℕ → M) (l : Fin e) (Dd : ℕ) :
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

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
