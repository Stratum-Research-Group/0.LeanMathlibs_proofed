import LargeCharacteristic.Stage.Basic
import LargeCharacteristic.BlowUp.Rees
import LargeCharacteristic.BlowUp.StageChartLocal
import LargeCharacteristic.BlowUp.FlatLocal

universe u

namespace LargeCharacteristic.BlowUp

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {r : ℕ}

theorem AffineStage.chart_regular_snc (st : AffineStage R r) (hS1 : st.S1) (hS2 : st.S2)
    (hS3 : st.S3) (Z : Set (Ideal R)) (hS4 : st.S4 Z) (hS6 : st.S6) (II : Ideal R)
    (hS7 : st.S7 II) (hfree : st.IsFree)
    (hZ : ∀ (x : Ideal R) [x.IsPrime],
      (x ∈ Z ↔ IsRegularLocalRing (Localization.AtPrime x) ∧ ¬ II ≤ x))
    (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    [hP : P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) ∧
      ∃ (m : ℕ) (a : Fin m → blowUpChart (st.J (c • st.lam)) g) (S : Finset (Fin m)),
        Ideal.span (Set.range fun i => algebraMap _ (Localization.AtPrime P) (a i)) =
          IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
        ringKrullDim (Localization.AtPrime P) = (m : WithBot ℕ∞) ∧
        ∀ P' : Ideal (blowUpChart (st.J (c • st.lam)) g), P'.IsPrime → P' ≤ P →
          (P'.comap (algebraMap R (blowUpChart (st.J (c • st.lam)) g)) ∈ Z ↔
            ∏ i ∈ S, a i ∉ P') := by
  classical
  have := stageChart_isNoetherianRing (st.J (c • st.lam)) g
  have := st.stageChart_isNoetherianRing_algebra hS1
  obtain ⟨q, hq, hg', hqP⟩ := st.stageChart_exists_liesOver hS1 hS2 hS3 c hc1 hc hg P
  have : q.IsPrime := hq.1
  obtain ⟨φ, hφl, hφf, hφm, hφz⟩ :=
    st.stageChart_localHom hS1 hS2 hS3 hfree c hc1 hc hg P q hq hg' hqP
  obtain ⟨e, t, deg, hdeg, htq, hτt, hspan, hdim⟩ :=
    st.stageChart_homogeneous_parameters hS1 hS6 q hq
  let : Algebra (Localization.AtPrime P) (Localization.AtPrime q) := φ.toAlgebra
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime q) := hφf
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime q)) := hφl
  have hm : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P) (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := hφm
  choose z u hzu hzmem using fun i => hφz (deg i) (t i) (hdeg i)
  refine ⟨(isRegularLocalRing_iff_of_flat_map_maximalIdeal hm).mpr (hS6 q hq).1, e, z,
    Finset.univ.filter (fun i => ∃ j, t i = st.tauElem j), ?_, ?_, ?_⟩
  · apply span_eq_maximalIdeal_of_flat_map_maximalIdeal hm
    rw [← hspan]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hi : (algebraMap (Localization.AtPrime P) (Localization.AtPrime q) ∘
          fun i => algebraMap _ (Localization.AtPrime P) (z i)) i =
          algebraMap st.algebra (Localization.AtPrime q) (t i) * ↑(u i)⁻¹ := by
        rw [hzu i, mul_assoc, Units.mul_inv, mul_one]
        rfl
      rw [hi]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show algebraMap st.algebra (Localization.AtPrime q) (t i) ∈ _
      rw [hzu i]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [← ringKrullDim_eq_of_flat_map_maximalIdeal hm, hdim]
  · intro P' hP' hle
    obtain ⟨q', hq', hq'q, hg'', hq'P', hcomap⟩ :=
      st.stageChart_generization hS1 hS2 hS3 hfree c hc1 hc hg P q hq hg' hqP P' hle
    have : q'.IsPrime := hq'.1
    have htz : ∀ i, t i ∈ q' ↔ z i ∈ P' := fun i =>
      hzmem i q' P' hq' hq'q hg'' hP' hle hq'P'
    rw [← hcomap, Ideal.IsPrime.prod_mem_iff]
    constructor
    · intro hZ
      rintro ⟨i, hi, hzi⟩
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      exact st.stageChart_tau_not_mem Z hS4 q' hZ j (hj ▸ (htz i).mpr hzi)
    · intro hS
      apply st.stageChart_comap_mem_of_tau_not_mem hS1 hS6 II hS7 Z hZ q' hq'
      intro j hj
      obtain ⟨i, hi⟩ := hτt j (hq'q hj)
      exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hi⟩, (htz i).mp (hi ▸ hj)⟩

theorem AffineStage.chart_principal (st : AffineStage R r) (hS1 : st.S1) (hS2 : st.S2)
    (hS3 : st.S3) (Z : Set (Ideal R)) (hS4 : st.S4 Z) (hS6 : st.S6) (II : Ideal R)
    (hS7 : st.S7 II) (hS8 : st.S8 II) (hfree : st.IsFree)
    (c : ℕ) (hc1 : 1 ≤ c)
    (hc : ∀ n : ℕ, 1 ≤ n → st.J ((n * c) • st.lam) = st.J (c • st.lam) ^ n)
    {g : R} (hg : g ∈ st.J (c • st.lam)) (P : Ideal (blowUpChart (st.J (c • st.lam)) g))
    [hP : P.IsPrime] :
    ∃ s ∉ P, ∃ h : Localization.Away s,
      II.map (algebraMap R (Localization.Away s)) = Ideal.span {h} ∧
        h ∈ nonZeroDivisors (Localization.Away s) := by
  have := stageChart_isNoetherianRing (st.J (c • st.lam)) g
  obtain ⟨g₀, h1, h2⟩ := st.stageChart_principal_local hS1 hS2 hS3 II hS7 hS8 hfree c hc1 hc hg P
  obtain ⟨s, hs, h3, h4⟩ := stageChart_spread_principal P _ _ h1 h2
  refine ⟨s, hs, _, ?_, h4⟩
  rw [← h3, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

end LargeCharacteristic.BlowUp
