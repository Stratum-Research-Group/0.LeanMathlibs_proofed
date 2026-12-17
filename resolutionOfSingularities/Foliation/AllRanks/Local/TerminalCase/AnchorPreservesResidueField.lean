import Foliation.AllRanks.Local.LieAlgebroid.GeometricObjects

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem one_notMem_supportPrime_of_isPrime {D : UniformizationData k Ω E} (hp : D.supportPrime.IsPrime) : (1 : D.A) ∉ D.supportPrime :=
  fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem coe_ne_zero_of_notMem_supportPrime {D : UniformizationData k Ω E} {b : D.A} (hb : b ∉ D.supportPrime) : (b : E) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact D.supportPrime.zero_mem

theorem exists_fraction_of_mem_O {D : UniformizationData k Ω E} (hp : D.supportPrime.IsPrime) {o : E} (ho : o ∈ D.localRing) :
    ∃ a b : D.A, b ∉ D.supportPrime ∧ o = (a : E) / (b : E) := by
  unfold UniformizationData.localRing at ho
  induction ho using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r =>
    refine ⟨⟨algebraMap k E r, D.A.algebraMap_mem r⟩, 1, one_notMem_supportPrime_of_isPrime hp, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    have h1 := coe_ne_zero_of_notMem_supportPrime hb
    have h2 := coe_ne_zero_of_notMem_supportPrime hb'
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]

theorem coe_A_mem_boundaryNormalization {D : UniformizationData k Ω E} {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) (a : D.A) : (a : E) ∈ D.boundaryNormalization := by
  have hO : (a : E) ∈ D.localRing := by
    unfold UniformizationData.localRing
    refine Algebra.subset_adjoin ⟨a, 1, one_notMem_supportPrime_of_isPrime hv.supportPrime_isPrime, by simp⟩
  have hK : (a : E) ∈ D.K := hv.A_subset_K a.2
  refine Algebra.mem_inf.2 ⟨?_, ?_⟩
  · show (a : E) ∈ integralClosure D.localRing E
    exact isIntegral_algebraMap (R := D.localRing) (x := (⟨a, hO⟩ : D.localRing))
  · have h : (a : E) ∈ D.adjoinBoundary := by
      unfold UniformizationData.adjoinBoundary
      rw [IntermediateField.mem_restrictScalars]
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin D.K (Set.range D.n)) (⟨a, hK⟩ : D.K)
    exact h

theorem isInMaximalIdeal_zero' (S : Subalgebra k E) : IsInMaximalIdeal S 0 := ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem anchor_maps_KT {D : UniformizationData k Ω E} {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {X : Derivation k E E} (hX : IsFoliationLogDerivation D X)
    {δ : Derivation k Ω Ω} (hδ : IsResidueDerivation D X δ) : ∀ w ∈ D.residueField, δ w ∈ D.residueField := by
  have hp := hv.supportPrime_isPrime
  obtain ⟨hloc, hnorm⟩ := hv.isNormalized

  have hgen : ∀ a : D.A, δ (D.ρ a) ∈ D.residueField := by
    intro a
    have haS := coe_A_mem_boundaryNormalization hv a
    have hXa : X a ∈ D.boundaryNormalization := hX.2.1 _ haS
    obtain ⟨o, hoO, hmax⟩ := hnorm ⟨X a, hXa⟩
    obtain ⟨a', b', hb', ho⟩ := exists_fraction_of_mem_O hp hoO
    have hres : IsResidue D (a : E) (D.ρ a) :=
      ⟨a, 1, one_notMem_supportPrime_of_isPrime hp, by simpa using isInMaximalIdeal_zero' D.boundaryNormalization, by simp⟩
    have hres' : IsResidue D (X a) (D.ρ a' / D.ρ b') := by
      refine ⟨a', b', hb', ⟨?_, ?_⟩, rfl⟩
      · rw [← ho]; exact sub_mem hXa o.2
      · rintro ⟨hm, hne, hinv⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmax
        apply hmax
        refine ⟨⟨⟨X a - o, by rw [← ho] at hm; exact hm⟩, ⟨(X a - o)⁻¹, by rw [← ho] at hinv; exact hinv⟩,
          Subtype.ext ?_, Subtype.ext ?_⟩, Subtype.ext rfl⟩
        · have : (X a - (o : E)) ≠ 0 := by rw [← ho] at hne; exact hne
          simp [this]
        · have : (X a - (o : E)) ≠ 0 := by rw [← ho] at hne; exact hne
          simp [this]
    rw [hδ.2 (a : E) haS _ _ hres hres']
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a', rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b', rfl⟩)
  intro w hw
  unfold UniformizationData.residueField at hw ⊢
  induction hw using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hgen a
  | algebraMap x => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx0 hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx0) 2)) hx
  | mul x y hx0 hy0 hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx0 hy) (mul_mem hy0 hx)

end Foliation.AllRanks.Local.TerminalCase
