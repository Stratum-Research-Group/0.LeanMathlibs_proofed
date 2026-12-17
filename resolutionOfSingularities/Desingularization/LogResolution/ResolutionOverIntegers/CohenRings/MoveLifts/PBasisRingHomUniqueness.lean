import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.AdicLiftingCharP

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinateUniqueness

section

variable {K : Type u} [Field K]

def partVanishingOn {σ : Type} (s : Finset σ) (F : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun d => if ∀ i ∈ s, d i = 0 then coeff d F else 0

theorem coeff_partVanishingOn {σ : Type} (s : Finset σ) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (partVanishingOn s F) = if ∀ i ∈ s, d i = 0 then coeff d F else 0 := rfl

theorem sub_partVanishingOn_mem_span_X {σ : Type} [DecidableEq σ] (s : Finset σ) (F : MvPowerSeries σ K) :
    F - partVanishingOn s F ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : partVanishingOn ∅ F = F := by ext d; simp [coeff_partVanishingOn]
    simp [this]
  | insert a s ha ih =>
    have hsplit : F - partVanishingOn (insert a s) F = (F - partVanishingOn s F) + (partVanishingOn s F - partVanishingOn (insert a s) F) := by ring
    rw [hsplit]
    refine Ideal.add_mem _ ih ?_
    have hdvd : X a ∣ partVanishingOn s F - partVanishingOn (insert a s) F := by
      rw [X_dvd_iff]
      intro m hm
      simp [coeff_partVanishingOn, hm]
    obtain ⟨H, hH⟩ := hdvd
    rw [hH]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩)

theorem mem_span_X_of_constantCoeff_eq_zero {σ : Type} [Finite σ] (F : MvPowerSeries σ K)
    (hF : constantCoeff F = 0) : F ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  classical
  have := Fintype.ofFinite σ
  have h := sub_partVanishingOn_mem_span_X (Finset.univ : Finset σ) F
  have hz : partVanishingOn Finset.univ F = 0 := by
    ext d
    rw [coeff_partVanishingOn]
    split_ifs with hd
    · have : d = 0 := Finsupp.ext fun i => hd i (Finset.mem_univ i)
      subst this
      simp [coeff_zero_eq_constantCoeff_apply, hF]
    · simp
  rwa [hz, sub_zero] at h

theorem span_X_le_ker_constantCoeff {σ : Type} :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ≤
      RingHom.ker (constantCoeff : MvPowerSeries σ K →+* K) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

theorem mk_span_X_eq_of_constantCoeff_eq {σ : Type} [Finite σ] {F G : MvPowerSeries σ K}
    (h : constantCoeff F = constantCoeff G) :
    Ideal.Quotient.mk (Ideal.span (Set.range (X : σ → MvPowerSeries σ K))) F =
      Ideal.Quotient.mk (Ideal.span (Set.range (X : σ → MvPowerSeries σ K))) G := by
  rw [Ideal.Quotient.eq]
  exact mem_span_X_of_constantCoeff_eq_zero _ (by rw [map_sub, h, sub_self])

theorem charP_mvPowerSeries (p : ℕ) [CharP K p] (σ : Type) : CharP (MvPowerSeries σ K) p :=
  charP_of_injective_ringHom (f := (C : K →+* MvPowerSeries σ K))
    (fun a b h => by simpa using congrArg (constantCoeff : MvPowerSeries σ K →+* K) h) p

theorem ringHom_eq_of_isPBasisOfRing {p : ℕ} [Fact p.Prime] [CharP K p] {d : ℕ} (x : Fin d → K)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p x) {σ : Type} [Finite σ] (τ τ' : K →+* MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (h : ∀ i, τ (x i) = τ' (x i)) : τ = τ' := by
  have := charP_mvPowerSeries (K := K) p σ
  have hx' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting.IsPBasis K p x := hx
  obtain ⟨φ, -, huniq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting.hasUniqueAdicLiftingCharP hx' (MvPowerSeries σ K)
    (Ideal.span (Set.range (X : σ → MvPowerSeries σ K)))
    ((Ideal.Quotient.mk _).comp τ) (fun i => τ (x i)) (fun i => rfl)
  have e1 := huniq τ ⟨rfl, fun i => rfl⟩
  have e2 := huniq τ' ⟨?_, fun i => (h i).symm⟩
  · rw [e1, e2]
  · ext f
    simp only [RingHom.comp_apply]
    exact mk_span_X_eq_of_constantCoeff_eq (by rw [h0, h0'])

theorem exists_ringHom_of_isPBasisOfRing {p : ℕ} [Fact p.Prime] [CharP K p] {d : ℕ} (x : Fin d → K)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p x) {σ : Type} [Finite σ] (w : Fin d → MvPowerSeries σ K)
    (hw : ∀ i, constantCoeff (w i) = x i) :
    ∃ q : K →+* MvPowerSeries σ K, (∀ f, constantCoeff (q f) = f) ∧ ∀ i, q (x i) = w i := by
  have := charP_mvPowerSeries (K := K) p σ
  have hx' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting.IsPBasis K p x := hx
  obtain ⟨φ, ⟨hφ0, hφx⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting.hasUniqueAdicLiftingCharP hx' (MvPowerSeries σ K)
    (Ideal.span (Set.range (X : σ → MvPowerSeries σ K)))
    ((Ideal.Quotient.mk _).comp (C : K →+* MvPowerSeries σ K)) w
    (fun i => by rw [RingHom.comp_apply]; exact mk_span_X_eq_of_constantCoeff_eq (by simp [hw]))
  refine ⟨φ, fun f => ?_, hφx⟩
  have h1 := congrArg (fun g => g f) hφ0
  simp only [RingHom.comp_apply] at h1
  have h3 := RingHom.mem_ker.1 (span_X_le_ker_constantCoeff (Ideal.Quotient.eq.1 h1))
  rwa [map_sub, constantCoeff_C, sub_eq_zero] at h3

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinateUniqueness
