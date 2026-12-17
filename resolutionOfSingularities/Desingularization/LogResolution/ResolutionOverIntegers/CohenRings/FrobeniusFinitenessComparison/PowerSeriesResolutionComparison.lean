import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.ResolutionOverPowerSeriesRings
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.EmbeddedResolutionComparison

theorem frobenius_eq_subtype_comp_rangeRestrictField (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] :
    frobenius κ p = (pthPowers p κ).subtype.comp (frobenius κ p).rangeRestrictField := by
  ext x; rfl

theorem isFrobeniusFinite_iff_isFiniteOverPthPowers (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p κ ↔ QuasiExcellentResolution.IsFiniteOverPthPowers p κ := by
  have hs : (pthPowers p κ).subtype.Finite ↔ QuasiExcellentResolution.IsFiniteOverPthPowers p κ :=
    RingHom.finite_algebraMap (A := pthPowers p κ) (B := κ)
  rw [← hs, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite, frobenius_eq_subtype_comp_rangeRestrictField]
  constructor
  · exact fun h => RingHom.Finite.of_comp_finite h
  · exact fun h => h.comp (RingHom.Finite.of_surjective _ (RingHom.rangeRestrictField_bijective _).2)

theorem isFiniteOverPthPowers_of_hasFinitePBasis (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (h : QuasiExcellentResolution.HasFinitePBasis p κ) : QuasiExcellentResolution.IsFiniteOverPthPowers p κ := by
  obtain ⟨e, s, -, hsp⟩ := h
  exact Module.Finite.of_fg_top ⟨(Set.finite_range _).toFinset, by simpa using hsp⟩

theorem isFrobeniusFinite_of_hasFinitePBasis (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (h : QuasiExcellentResolution.HasFinitePBasis p κ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p κ :=
  (isFrobeniusFinite_iff_isFiniteOverPthPowers p κ).2 (isFiniteOverPthPowers_of_hasFinitePBasis p κ h)

def truncZeroExponentsOn {σ : Type*} {R : Type*} [CommRing R] (s : Finset σ) (f : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun n => if ∀ i ∈ s, n i = 0 then MvPowerSeries.coeff n f else 0

theorem sub_truncZeroExponentsOn_mem_span_X {σ : Type*} {R : Type*} [CommRing R] [DecidableEq σ] (s : Finset σ)
    (f : MvPowerSeries σ R) :
    f - truncZeroExponentsOn s f ∈ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ R)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : truncZeroExponentsOn ∅ f = f := by
      funext n; simp [truncZeroExponentsOn, MvPowerSeries.coeff_apply]
    rw [this, sub_self]; exact Ideal.zero_mem _
  | insert a s ha ih =>
    have hdvd : (MvPowerSeries.X a : MvPowerSeries σ R) ∣ truncZeroExponentsOn s f - truncZeroExponentsOn (insert a s) f := by
      rw [MvPowerSeries.X_dvd_iff]
      intro n hn
      simp only [map_sub, MvPowerSeries.coeff_apply, truncZeroExponentsOn, Finset.mem_insert, forall_eq_or_imp, hn,
        true_and, sub_self]
    obtain ⟨g, hg⟩ := hdvd
    have : f - truncZeroExponentsOn (insert a s) f = (f - truncZeroExponentsOn s f) + (truncZeroExponentsOn s f - truncZeroExponentsOn (insert a s) f) := by ring
    rw [this, hg]
    exact Ideal.add_mem _ ih (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩))

theorem sub_C_constantCoeff_mem_span_X {m : ℕ} {R : Type u} [CommRing R] (f : MvPowerSeries (Fin m) R) :
    f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
      Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) R)) := by
  have : truncZeroExponentsOn Finset.univ f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
    ext n
    rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_apply]
    unfold truncZeroExponentsOn
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact absurd (Finsupp.ext fun i => h1 i (Finset.mem_univ i)) h2
    · exact absurd (fun i _ => by rw [h2]; rfl) h1
    · rfl
  rw [← this]; exact sub_truncZeroExponentsOn_mem_span_X _ f

theorem mem_maximalIdeal_iff_constantCoeff_mem {σ : Type*} {R : Type*} [CommRing R] [IsLocalRing R]
    (f : MvPowerSeries σ R) : f ∈ maximalIdeal (MvPowerSeries σ R) ↔
      MvPowerSeries.constantCoeff f ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]

theorem maximalIdeal_mvPowerSeries_eq_primeAndVariablesIdeal (p : ℕ) (O : Type u) [CommRing O] [IsLocalRing O] (m : ℕ)
    (hp : maximalIdeal O = Ideal.span {(p : O)}) :
    maximalIdeal (MvPowerSeries (Fin m) O) = QuasiExcellentResolution.primeAndVariablesIdeal p O m := by
  apply le_antisymm
  · intro f hf
    have hc := (mem_maximalIdeal_iff_constantCoeff_mem f).1 hf
    rw [hp, Ideal.mem_span_singleton] at hc
    obtain ⟨a, ha⟩ := hc
    have h1 : f = (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) +
        MvPowerSeries.C a * (p : MvPowerSeries (Fin m) O) := by
      rw [ha, map_mul, map_natCast]; ring
    rw [h1]
    refine Ideal.add_mem _ (Ideal.span_mono (Set.subset_insert _ _) (sub_C_constantCoeff_mem_span_X f))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · rw [QuasiExcellentResolution.primeAndVariablesIdeal, Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, mem_maximalIdeal_iff_constantCoeff_mem, map_natCast, hp]
      exact Ideal.mem_span_singleton_self _
    · rw [SetLike.mem_coe, mem_maximalIdeal_iff_constantCoeff_mem, MvPowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.EmbeddedResolutionComparison
