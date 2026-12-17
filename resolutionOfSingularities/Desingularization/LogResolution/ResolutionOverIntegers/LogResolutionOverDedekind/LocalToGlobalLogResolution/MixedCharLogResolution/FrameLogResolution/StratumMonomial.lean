import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartLogCoordinatesAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceStrataIrreducible
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogStratifiedFaceStrata
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DualMonomialsOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryEquationCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart hiding isUnitIn_div isUnitIn_inv isUnitIn_mono isUnitIn_mul isUnitIn_one isUnitIn_pow isUnitIn_zpow ord_eq_of_isUnitIn_div_zpow

universe u

theorem exists_equiv_eq_single_of_sum_eq_single {n k : ℕ} (a : Fin n → Fin k → ℕ) (b : Fin k → Fin n → ℤ) (hb0 : ∀ l j, 0 ≤ b l j)
    (hbne : ∀ l, b l ≠ 0) (hsum : ∀ i, (Pi.single i 1 : Fin n → ℤ) = ∑ l, a i l • b l)
    (hsurj : ∀ l, ∃ i, a i l ≠ 0) : ∃ σ : Fin n ≃ Fin k, ∀ i l, a i l = if l = σ i then 1 else 0 := by
  classical
  have hco : ∀ i j, (if j = i then (1 : ℤ) else 0) = ∑ l, (a i l : ℤ) * b l j := by
    intro i j
    have := congrFun (hsum i) j
    rw [Finset.sum_apply] at this
    simp only [Pi.single_apply, Pi.smul_apply, nsmul_eq_mul] at this
    exact this
  have hterm : ∀ i j l, (a i l : ℤ) * b l j ≤ if j = i then 1 else 0 := by
    intro i j l
    rw [hco i j]
    exact Finset.single_le_sum (f := fun l => (a i l : ℤ) * b l j)
      (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hb0 l j)) (Finset.mem_univ l)
  have hkey : ∀ i l, a i l ≠ 0 → a i l = 1 ∧ b l = Pi.single i 1 := by
    intro i l hne
    have ha1 : (1 : ℤ) ≤ a i l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
    have hoff : ∀ j, j ≠ i → b l j = 0 := by
      intro j hj
      have h := hterm i j l
      rw [if_neg hj] at h
      have := hb0 l j
      nlinarith
    have hbi : b l i ≠ 0 := by
      intro h0
      apply hbne l
      funext j
      by_cases hj : j = i
      · rw [hj, h0]; rfl
      · exact hoff j hj
    have hbi1 : 1 ≤ b l i := by have := hb0 l i; omega
    have h := hterm i i l
    rw [if_pos rfl] at h
    have hai : (a i l : ℤ) = 1 := by nlinarith
    have hbl : b l i = 1 := by nlinarith
    refine ⟨by exact_mod_cast hai, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; rw [hbl, Pi.single_eq_same]
    · rw [hoff j hj, Pi.single_eq_of_ne hj]
  have hex : ∀ i, ∃ l, a i l ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have := hco i i
    rw [if_pos rfl] at this
    simp [hall] at this
  have huniq : ∀ i l l', a i l ≠ 0 → a i l' ≠ 0 → l = l' := by
    intro i l l' h1 h2
    by_contra hne
    have h := hco i i
    rw [if_pos rfl] at h
    have hle : ∑ l'' ∈ ({l, l'} : Finset (Fin k)), (a i l'' : ℤ) * b l'' i ≤ ∑ l'', (a i l'' : ℤ) * b l'' i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (hb0 x i))
    rw [Finset.sum_pair hne, (hkey i l h1).1, (hkey i l' h2).1, (hkey i l h1).2, (hkey i l' h2).2] at hle
    simp at hle
    omega
  let σf : Fin n → Fin k := fun i => Classical.choose (hex i)
  have hσ : ∀ i, a i (σf i) ≠ 0 := fun i => Classical.choose_spec (hex i)
  have hinj : Function.Injective σf := by
    intro i i' h
    have h1 := (hkey i (σf i) (hσ i)).2
    have h2 := (hkey i' (σf i') (hσ i')).2
    rw [h] at h1
    have := congrFun (h1.symm.trans h2) i
    by_contra hne
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this
  have hsur : Function.Surjective σf := by
    intro l
    obtain ⟨i, hi⟩ := hsurj l
    exact ⟨i, (huniq i l (σf i) hi (hσ i)).symm⟩
  refine ⟨Equiv.ofBijective σf ⟨hinj, hsur⟩, fun i l => ?_⟩
  show a i l = if l = σf i then 1 else 0
  by_cases hl : l = σf i
  · rw [if_pos hl, hl]; exact (hkey i _ (hσ i)).1
  · rw [if_neg hl]
    by_contra hne
    exact hl (huniq i l (σf i) hne (hσ i))

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}

theorem exists_stratum_monomial_mem_nonUnitsIn (hGS : IsGoodChartSpace p F D V) {u : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hu : u ∈ V)
    (C : LogCoordinates u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D u)) (hCQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ ρ ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), u ≤ ρ ∧ ρ ∈ spec u ∧
      ∀ a ∈ C.Q, a ≠ 0 → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ∈ nonUnitsIn ρ := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hVv : IsNormalVariety V := hGS.2.2.1
  have hπI := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors hGS
  have hπR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D u ⊆ u := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isCoherentIdeal_apply_subset hVv hπI hu
  have hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ (⊥ : AddSubmonoid (Fin C.r → ℤ)) → a ∈ (⊥ : AddSubmonoid (Fin C.r → ℤ)) := by
    intro a ha b hb hab
    rw [AddSubmonoid.mem_bot] at hab ⊢
    funext i
    have h1 := (hCQ a).1 ha i
    have h2 := (hCQ b).1 hb i
    have h3 := congrFun hab i
    simp only [Pi.add_apply, Pi.zero_apply] at h3 ⊢
    omega
  obtain ⟨η, hηR, -, hηchar⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.faceStrataIrreducible p K F D V hGS u hu C ⊥ bot_le hface
  have hηV : η ∈ V ∧ u ≤ η := (hV.gen hVv hu).mp hηR
  have hQR : ∀ b ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ u := fun b hb => (monomial_mem_boundaryMonoid hπR C hb).1.1
  have hnon : ∀ b ∈ C.Q, b ≠ 0 → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ nonUnitsIn η := by
    intro b hb hb0
    refine ⟨hηV.2 (hQR b hb), fun hU => ?_⟩
    exact ((hηchar η hηR).mpr le_rfl) b hb (by rw [AddSubmonoid.mem_bot]; exact hb0) hU
  let E : Set K := {x | ∃ b ∈ C.Q, b ≠ 0 ∧ x = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b}
  have hEη : E ⊆ η := by rintro x ⟨b, hb, -, rfl⟩; exact hηV.2 (hQR b hb)
  have hEsub : E ⊆ nonUnitsIn η ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η := by
    rintro x ⟨b, hb, hb0, rfl⟩
    exact ⟨hnon b hb hb0, mem_boundaryMonoid_of_le hI hVv hπI hu hηV.1 hηV.2 (monomial_mem_boundaryMonoid hπR C hb).1⟩
  have hrad : nonUnitsIn η ⊆ radicalIn η E := by
    intro x hx
    by_contra hxr
    have hxJ : (⟨x, hx.1⟩ : η) ∉ (Ideal.span {z : η | (z : K) ∈ E}).radical :=
      fun h => hxr ((mem_radicalIn_iff_mem_radical_span hEη _).mpr h)
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hxJ
    push Not at hxJ
    obtain ⟨P, ⟨hJP, hP⟩, hxP⟩ := hxJ
    have hη' : localizationAt η P ∈ spec η := ⟨P, hP, rfl⟩
    have hη'R : localizationAt η P ∈ spec u := hB.trans hηR hη'
    have hle : localizationAt η P ≤ η := (hηchar _ hη'R).mp (by
      intro b hb hbF hU
      have hb0 : b ≠ 0 := by rwa [AddSubmonoid.mem_bot] at hbF
      have hz : (⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b, hEη ⟨b, hb, hb0, rfl⟩⟩ : η) ∈ P :=
        hJP (Ideal.subset_span ⟨b, hb, hb0, rfl⟩)
      exact (AwayLocalization.isUnitIn_localizationAt_iff hP ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b, hEη ⟨b, hb, hb0, rfl⟩⟩).mp hU hz)
    have hxU : IsUnitIn (localizationAt η P) x := (AwayLocalization.isUnitIn_localizationAt_iff hP ⟨x, hx.1⟩).mpr hxP
    exact hx.2 (isUnitIn_of_le hle hxU)
  have hst : IsStratum (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η :=
    ⟨BoundaryIdealCoherence.isLogRegular_boundaryIdealWithDivisors hGS hηV.1, fun x hx => radicalIn_subset_of_subset hEsub (hrad hx)⟩
  exact ⟨η, ⟨hηV.1, hst⟩, hηV.2, hηR, hnon⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
