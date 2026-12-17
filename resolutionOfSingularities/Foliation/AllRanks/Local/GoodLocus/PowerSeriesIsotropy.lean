import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesCotangentStatements
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodBasisIndependence
import Foliation.CodimOne.ClosedForms.LogFrobeniusIteration

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts MvPowerSeries CodimOne.PowerSeries CodimOne.ClosedForms

noncomputable section

section Base

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem mvPowerSeries_mem_maximalIdeal_iff (f : MvPowerSeries σ K) :
    f ∈ maximalIdeal (MvPowerSeries σ K) ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    not_not]

theorem mvPowerSeries_X_mem_maximalIdeal (i : σ) : (X i : MvPowerSeries σ K) ∈ maximalIdeal (MvPowerSeries σ K) := by
  rw [mvPowerSeries_mem_maximalIdeal_iff]; simp

theorem mvPowerSeries_sub_C_constantCoeff_mem_maximalIdeal (f : MvPowerSeries σ K) :
    f - C (constantCoeff f) ∈ maximalIdeal (MvPowerSeries σ K) := by
  rw [mvPowerSeries_mem_maximalIdeal_iff]; simp

theorem constantCoeff_pderiv_of_mem_sq (s : σ) {g : MvPowerSeries σ K} (hg : g ∈ maximalIdeal (MvPowerSeries σ K) ^ 2) :
    constantCoeff (MvPowerSeries.pderiv (R := K) s g) = 0 := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, (mvPowerSeries_mem_maximalIdeal_iff a).1 ha,
      (mvPowerSeries_mem_maximalIdeal_iff b).1 hb, MulZeroClass.zero_mul, MulZeroClass.zero_mul, add_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, add_zero]

theorem constantCoeff_pderiv_sum_mul_X (s : σ) (b : σ → MvPowerSeries σ K) :
    constantCoeff (MvPowerSeries.pderiv (R := K) s (∑ i, b i * X i)) = constantCoeff (b s) := by
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single s]
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, pderiv_X_self]
    simp
  · intro i _ hi
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, pderiv_X_of_ne hi]
    simp
  · simp

variable [CharZero K]

theorem sub_linearTerm_mem_sq (f : MvPowerSeries σ K) (h0 : f ∈ maximalIdeal (MvPowerSeries σ K)) :
    f - ∑ j, C (constantCoeff (MvPowerSeries.pderiv (R := K) j f)) * X j ∈ maximalIdeal (MvPowerSeries σ K) ^ 2 := by
  rw [pow_two]
  exact LogFrobenius.sub_sum_linearCoeff_mem_sq f ((mvPowerSeries_mem_maximalIdeal_iff f).1 h0)

theorem basis_coeffs_mem_maximalIdeal_of_mem_smul
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {q : ℕ}
    {b : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hb : IsBasisOfDerivationSubmodule K TT b)
    {Z : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hZ : Z ∈ maximalIdeal (MvPowerSeries σ K) • TT) :
    ∃ γ : Fin q → MvPowerSeries σ K, (∀ j, γ j ∈ maximalIdeal (MvPowerSeries σ K)) ∧ Z = ∑ j, γ j • b j := by
  refine Submodule.smul_induction_on (p := fun Z => ∃ γ : Fin q → MvPowerSeries σ K,
    (∀ j, γ j ∈ maximalIdeal (MvPowerSeries σ K)) ∧ Z = ∑ j, γ j • b j) hZ ?_ ?_
  · intro r hr T hT
    obtain ⟨t, ht, -⟩ := hb.2 T hT
    refine ⟨fun j => r * t j, fun j => Ideal.mul_mem_right _ _ hr, ?_⟩
    rw [ht, Finset.smul_sum]
    simp [smul_smul]
  · rintro x y ⟨γ, hγ, rfl⟩ ⟨γ', hγ', rfl⟩
    refine ⟨γ + γ', fun j => add_mem (hγ j) (hγ' j), ?_⟩
    simp [add_smul, Finset.sum_add_distrib]

theorem isotropy_conormal_of_vanishing_at_origin : PowerSeriesSingularCotangentBases.{u, v} := by
  intro K _ _ σ _ _ TT hM
  refine ⟨fun Y => ⟨fun h => h.1, fun h => ⟨h, hM Y h⟩⟩, fun f => ⟨fun h => h.1, fun h => ⟨h, fun Y hY => hM Y hY f⟩⟩,
    ?_, ?_, ?_⟩
  · intro q b hb
    refine ⟨fun j => ⟨hb.1 j, hM _ (hb.1 j)⟩, ?_, ?_⟩
    · intro Y hY
      obtain ⟨t, ht, -⟩ := hb.2 Y hY.1
      exact ⟨t, by rw [← ht, sub_self]; exact Submodule.zero_mem _⟩
    · intro β hβ j
      obtain ⟨γ, hγ, he⟩ := basis_coeffs_mem_maximalIdeal_of_mem_smul hb hβ
      have hmem : ∑ j, β j • b j ∈ TT := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb.1 j)
      obtain ⟨t, -, huniq⟩ := hb.2 _ hmem
      have h1 := huniq β rfl
      have h2 := huniq γ he
      rw [h1, ← h2]
      exact hγ j
  · intro c e
    refine ⟨fun i => ⟨mvPowerSeries_X_mem_maximalIdeal _, fun Y hY => hM Y hY _⟩, ?_, ?_⟩
    · intro g hg
      refine ⟨fun i => C (constantCoeff (MvPowerSeries.pderiv (R := K) (e i) g)), ?_⟩
      have := sub_linearTerm_mem_sq g hg.1
      rwa [← Equiv.sum_comp e (fun j => C (constantCoeff (MvPowerSeries.pderiv (R := K) j g)) * X j)] at this
    · intro β hβ i
      have h := constantCoeff_pderiv_of_mem_sq (e i) hβ
      have hs : ∑ l, β l * (X (e l) : MvPowerSeries σ K) = ∑ j, β (e.symm j) * X j := by
        rw [← Equiv.sum_comp e (fun j : σ => β (e.symm j) * X j)]
        simp
      rw [hs, constantCoeff_pderiv_sum_mul_X] at h
      rw [mvPowerSeries_mem_maximalIdeal_iff]
      simpa using h
  · intro Y hY i
    exact sub_linearTerm_mem_sq _ (hM Y hY (X i))

theorem mvPowerSeries_residue_algebraMap_surjective : Function.Surjective
    ((residue (MvPowerSeries σ K)).comp (algebraMap K (MvPowerSeries σ K))) := by
  intro y
  obtain ⟨f, rfl⟩ := residue_surjective y
  refine ⟨constantCoeff f, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  have := mvPowerSeries_sub_C_constantCoeff_mem_maximalIdeal f
  rw [← neg_mem_iff, neg_sub] at this
  simpa [MvPowerSeries.algebraMap_apply] using this

theorem matrix_isNilpotent_reindexAlgEquiv_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix ι ι K) : IsNilpotent (Matrix.reindexAlgEquiv K K e M) ↔ IsNilpotent M := by
  constructor
  · intro h
    have := h.map (Matrix.reindexAlgEquiv K K e).symm
    simpa using this
  · intro h
    exact h.map _

theorem isStronglyGood_iff_no_nilpotent_linearPartMatrix_combination : PowerSeriesStronglyGoodIffLinearParts.{u, v} := by
  intro K _ _ _ σ _ _ TT hM q b hb
  obtain ⟨-, -, h3, h4, h5⟩ := isotropy_conormal_of_vanishing_at_origin K σ TT hM
  set e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm with he
  set A : Fin q → Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) K := fun j =>
    Matrix.reindexAlgEquiv K K e.symm (linearPartMatrix K (b j)) with hA
  have hw : IsActionWitness TT b (fun i => (X (e i) : MvPowerSeries σ K))
      (fun j i l => algebraMap K (MvPowerSeries σ K) (A j i l)) := by
    refine ⟨h3 q b hb, h4 _ e, fun j i => ?_⟩
    have h := h5 (b j) (hb.1 j) (e i)
    rw [← Equiv.sum_comp e (fun l => C (linearPartMatrix K (b j) (e i) l) * (X l : MvPowerSeries σ K))] at h
    simpa [hA, Matrix.reindexAlgEquiv_apply, MvPowerSeries.algebraMap_apply] using h
  rw [isStronglyGood_iff_of_residueField_isAlgClosed mvPowerSeries_residue_algebraMap_surjective A hw]
  have hsum : ∀ cv : Fin q → K, ∑ j, cv j • A j = Matrix.reindexAlgEquiv K K e.symm (∑ j, cv j • linearPartMatrix K (b j)) := by
    intro cv
    simp [hA, map_sum, map_smul]
  simp only [hsum, matrix_isNilpotent_reindexAlgEquiv_iff]

end Base

end

end Foliation.AllRanks.Local.GoodLocus
