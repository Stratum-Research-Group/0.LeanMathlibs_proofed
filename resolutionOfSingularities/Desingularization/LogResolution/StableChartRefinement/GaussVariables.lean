import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ResidueIntegrality
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem PushedValuationWithFamilies.isGaussTuple_gaussVariable (Y : PushedValuationWithFamilies X) : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := by
  have h := isGaussTuple_of_le (le_sup_left : K ≤ adjoinTuple K a) Y.gauss
  refine ⟨fun i => by fin_cases i; exact Y.nnnorm_gaussVariable, fun q d => ?_⟩
  have h2 := h.2 (MvPolynomial.rename (Fin.castAdd _) q) (d.mapDomain (Fin.castAdd _))
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective _ _),
    MvPolynomial.eval₂_rename] at h2
  have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ∘ Fin.castAdd (X.e + X.e) = ![Y.u] :=
    funext fun i => Fin.append_left _ _ i
  rw [e1, Fin.prod_univ_add] at h2
  simpa [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective _ _)] using h2

theorem GaussExtension.isGaussTuple_gaussVars (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val Z.b Z.r := by
  refine isGaussTuple_of_le (le_trans (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_left) Z.gauss
  refine le_trans (adjoin.mono _ _ _ ?_) le_sup_right
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩

variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem GaussExtension.full_adjoinTuple_gaussVars (Z : GaussExtension Y) : IsFull (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) :=
  (isFull_iff_isFull_adjoinTuple (X.vff.adjoinTuple norm_algebraMap_eq_one_of_ne_zero ![Y.u]).1.1 (fun i => (Z.r_mem i).1) Z.isGaussTuple_gaussVars).1
    (X.isFull_adjoinTuple (fun i => by fin_cases i; exact Y.ru_pos) Y.isGaussTuple_gaussVariable)

theorem numMonomialCoords_pos_of_norm_lt_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ L)
    (h0 : f ≠ 0) (h1 : ‖f‖ < 1) : 0 < C.r := by
  have hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω) := fun c => by
    rw [← Subfield.map_bot (algebraMap k Ω)]; exact ⟨c, Desingularization.LogResolution.IsPerfectPrimeField.prime c, rfl⟩
  obtain ⟨n, hn, α, h⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C f hf h0
  refine Nat.pos_of_ne_zero fun hr => ?_
  haveI : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
  rw [laurentMonomial, Fintype.prod_empty, map_one] at h
  exact absurd h (pow_lt_one₀ zero_le' (show normValuation Ω f < 1 from NNReal.coe_lt_one.1 h1) hn.ne').ne

end Desingularization.LogResolution.PushedBall
