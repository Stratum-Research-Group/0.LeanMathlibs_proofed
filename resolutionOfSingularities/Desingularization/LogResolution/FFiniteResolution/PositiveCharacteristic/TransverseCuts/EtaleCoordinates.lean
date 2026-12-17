import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TaylorCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem twistedDerivation_map_one {M : Type u} [CommRing M] [Algebra k M] (σ : K →ₐ[Desingularization.LogResolution.primeSubfield k] M) (δ : K →ₗ[Desingularization.LogResolution.primeSubfield k] M)
    (hδ : ∀ f g, δ (f * g) = σ f * δ g + σ g * δ f) : δ 1 = 0 := by
  have h := hδ 1 1
  simp only [mul_one, map_one, one_mul] at h
  have h2 : δ 1 + δ 1 - δ 1 = δ 1 := by abel
  rw [← h, sub_self] at h2
  exact h2.symm

theorem eq_zero_of_isPGenerating {M : Type u} [CommRing M] (σ : K →+* M) (δ : K → M)
    (hadd : ∀ f g, δ (f + g) = δ f + δ g) (hmul : ∀ f g, δ (f * g) = σ f * δ g + σ g * δ f)
    (A : Subalgebra k K) (S : Set K) (hG : IsPGenerating A S) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (hS : ∀ x ∈ S, δ x = 0) : ∀ f, δ f = 0 := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hG.1
  have hz : δ 0 = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    exact (add_eq_left.1 h.symm)
  have hneg : ∀ g, δ (-g) = -δ g := fun g => by
    have h := hadd g (-g)
    rw [add_neg_cancel, hz] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  have hd1 : δ 1 = 0 := by
    have h := hmul 1 1
    simp only [mul_one, map_one, one_mul] at h
    have h2 : δ 1 + δ 1 - δ 1 = δ 1 := by abel
    rw [← h, sub_self] at h2
    exact h2.symm
  have hpow : ∀ g (n : ℕ), δ (g ^ (n + 1)) = ((n + 1 : ℕ) : M) * σ g ^ n * δ g := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hmul, ih, map_pow]
      push_cast; ring
  have hpp : ∀ g, δ (g ^ ringExpChar K) = 0 := by
    intro g
    obtain ⟨n, hn⟩ : ∃ n, ringExpChar K = n + 1 := ⟨ringExpChar K - 1, by have := hp.one_lt; omega⟩
    rw [hn, hpow, ← hn]
    have h0 : ((ringExpChar K : ℕ) : M) = 0 := by
      rw [← map_natCast σ, CharP.cast_eq_zero K (ringExpChar K), map_zero]
    rw [h0, zero_mul, zero_mul]
  let T : Subring K :=
    { carrier := {g | δ g = 0}
      mul_mem' := fun {f g} hf hg => by
        show δ (f * g) = 0
        rw [hmul, show δ f = 0 from hf, show δ g = 0 from hg]; ring
      add_mem' := fun {f g} hf hg => by
        show δ (f + g) = 0
        rw [hadd, show δ f = 0 from hf, show δ g = 0 from hg, add_zero]
      one_mem' := hd1
      zero_mem' := hz
      neg_mem' := fun {f} hf => by
        show δ (-f) = 0
        rw [hneg, show δ f = 0 from hf, neg_zero] }
  have hle : Subring.closure ({z | ∃ g ∈ A, z = g ^ ringExpChar K} ∪ S) ≤ T := by
    rw [Subring.closure_le]
    rintro z (⟨g, -, rfl⟩ | hz')
    · exact hpp g
    · exact hS z hz'
  have hA : ∀ a ∈ A, δ a = 0 := fun a ha => hle (hG.2.2 a ha)
  intro f
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac f
  have e1 := hmul (a / b) b
  rw [div_mul_cancel₀ a hb0, hA a ha, hA b hb, mul_zero, zero_add] at e1
  have e2 : σ b⁻¹ * σ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  calc δ (a / b) = (σ b⁻¹ * σ b) * δ (a / b) := by rw [e2, one_mul]
    _ = σ b⁻¹ * (σ b * δ (a / b)) := by ring
    _ = 0 := by rw [← e1, mul_zero]

theorem exists_isEtaleCoordinates_allCoords (hGC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartOnBasicOpen k) (hLogChartTaylorMapExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartTaylorMapExistsUnique k) {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hR : IsPoint R) (hC : IsSimpleNormalCrossings C) :
    ∃ D : Fin (C.r + C.c + C.d) → Derivation (Desingularization.LogResolution.primeSubfield k) K K, IsEtaleCoordinates R (allCoords C) D := by
  classical
  have hB := subalgebraSpec_properties k
  obtain ⟨A, hA, hRA⟩ := hR
  let π' : IdealSheaf k K := fun R' => spanIn R' {1}
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π' A R hA hRA
    ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 A.one_mem, fun _ _ => rfl⟩ (toFreeCoord C hC)
  have hs0 : s ≠ 0 := hsU.2.1
  have hRA' : R ∈ spec (localizationAway A s) := by
    rw [(hB.away_chart hA hsA hs0).2]; exact ⟨hRA, hsU⟩
  obtain ⟨-, hA'R, hfracR⟩ := hB.spec_iff.1 hRA'
  obtain ⟨hτex, -⟩ := hLogChartTaylorMapExistsUnique K π' (localizationAway A s) _ _ _ _ _ _ _ _ hLC
  obtain ⟨τ₀, hT₀, hcoef⟩ := hτex 1
  let τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) K := τ₀
  have hT : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsTaylorMap (k := k) (toFreeCoord C hC).e (toFreeCoord C hC).y (toFreeCoord C hC).W 1 τ := hT₀
  have h0 : ∀ f, constantCoeff (τ f) = f := hT.1
  have hcA : ∀ f ∈ localizationAway A s, ∀ d, coeff d (τ f) ∈ localizationAway A s :=
    fun f hf d => hcoef (Subalgebra.one_mem _) f hf d
  let D : Fin (C.r + C.c + C.d) → Derivation (Desingularization.LogResolution.primeSubfield k) K K := fun m => derivationOfExpansion τ h0 (freeChartIndex C m)
  have hDt : ∀ l m, D l (allCoords C m) = if l = m then 1 else 0 := by
    intro l m
    show coeff (Finsupp.single (freeChartIndex C l) 1) (τ (allCoords C m)) = _
    rw [isTaylorMap_apply_allCoords C hC τ hT m, map_add, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
    simp only [zero_add, Finsupp.single_left_inj (one_ne_zero' ℕ), (freeChartIndex_injective C).eq_iff]
  refine ⟨D, allCoords_mem C hC, ?_, hDt, ?_⟩
  · intro m g hg
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfracR g hg
    have hb0 : b ≠ 0 := hbU.2.1
    have hDa : D m a ∈ R := hA'R (hcA a ha _)
    have hDb : D m b ∈ R := hA'R (hcA b hb _)
    have e1 := (D m).leibniz (a / b) b
    rw [div_mul_cancel₀ a hb0, smul_eq_mul, smul_eq_mul] at e1
    have hq : D m (a / b) = (D m a - a / b * D m b) * b⁻¹ := by
      rw [e1]; field_simp; ring
    rw [hq]
    exact R.mul_mem (R.sub_mem hDa (R.mul_mem hg hDb)) hbU.2.2
  · intro M _ _ σ δ hδ f
    let δ' : K → M := fun g => δ g - ∑ m, σ (D m g) * δ (allCoords C m)
    suffices hz : ∀ g, δ' g = 0 by exact sub_eq_zero.1 (hz f)
    have hadd : ∀ f g, δ' (f + g) = δ' f + δ' g := by
      intro f g
      simp only [δ', map_add, add_mul, Finset.sum_add_distrib]; abel
    have hmul : ∀ f g, δ' (f * g) = σ f * δ' g + σ g * δ' f := by
      intro f g
      have e1 : ∑ m, σ (D m (f * g)) * δ (allCoords C m) =
          σ f * ∑ m, σ (D m g) * δ (allCoords C m) + σ g * ∑ m, σ (D m f) * δ (allCoords C m) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring
      simp only [δ']
      rw [hδ, e1]; ring
    have hdt : ∀ m, δ' (allCoords C m) = 0 := by
      intro m
      simp only [δ', hDt]
      simp [Finset.sum_ite_eq']
    have hy' : ∀ j : Fin (C.r + C.c), δ' (Fin.append (fun i => (C.e i : K)) C.y j) = 0 := fun j => by
      have h := hdt (Fin.castAdd C.d j)
      rwa [allCoords, Fin.append_left] at h
    have hW' : ∀ l : Fin C.d, δ' (C.W l) = 0 := fun l => by
      have h := hdt (Fin.natAdd (C.r + C.c) l)
      rwa [allCoords, Fin.append_right] at h
    have hd1' : δ' 1 = 0 := by
      have h := hmul 1 1
      simp only [mul_one, map_one, one_mul] at h
      have h2 : δ' 1 + δ' 1 - δ' 1 = δ' 1 := by abel
      rw [← h, sub_self] at h2
      exact h2.symm
    refine eq_zero_of_isPGenerating σ.toRingHom δ' hadd hmul (localizationAway A s) _ hLC.2.2.2.2.1 hLC.1.2.1 ?_
    rintro g ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · haveI : IsEmpty (Fin (toFreeCoord C hC).r) := by rw [toFreeCoord_numMonomials]; infer_instance
      have hm : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial (toFreeCoord C hC).e a = 1 := by simp [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial]
      rw [hm]; exact hd1'
    · exact hy' j
    · exact hW' l

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
