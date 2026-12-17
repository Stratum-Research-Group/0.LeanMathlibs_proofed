import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GeneratedByBoundaryMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryMonomialGeneration

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem boundaryIdealWithDivisors_subset {m : ℕ} (π : IdealSheaf k K) (D : Fin m → Set (Subalgebra k K)) (S : Subalgebra k K) (G : Set K)
    (hG : π S = spanIn S G) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D S ⊆ π S := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
  rw [hG]
  intro x hx
  refine (Submodule.span_le.2 ?_) hx
  rintro f ⟨a, ha, b, hb, rfl⟩
  have hbS : b ∈ S := hb.1
  have := Submodule.smul_mem (Submodule.span S G) (⟨b, hbS⟩ : S) ha
  simpa [Subalgebra.smul_def, mul_comm] using this

theorem spanIn_subset_radicalIn_of_pow_mem {S : Subalgebra k K} {w α : K} (hw : w ∈ S) {n : ℕ} (hn : w ^ n ∈ spanIn S {α}) :
    spanIn S {w} ⊆ radicalIn S {α} := by
  intro x hx
  unfold spanIn at hx hn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx hn
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, ht⟩ := hn
  refine ⟨?_, n, ?_⟩
  · rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem s.2 hw
  · unfold spanIn
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨s ^ n * t, ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at ht ⊢
    rw [mul_pow, ← ht]; ring

theorem ne_zero_and_mem_of_eq_spanIn_singleton (hI : IdealSheafProperties k) [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} {x : K}
    (hWo : IsOpenSubspace W W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) (e : J R = spanIn R {x}) : x ≠ 0 ∧ x ∈ R := by
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hWo hJ hR
  have hxJ : x ∈ J R := by rw [e]; exact Submodule.subset_span (Set.mem_singleton x)
  refine ⟨fun hx0 => hf0 ?_, hsub hxJ⟩
  have hfJ : f ∈ J R := by rw [hT]; exact Submodule.subset_span hfT
  rw [e, hx0] at hfJ
  unfold spanIn at hfJ
  rw [SetLike.mem_coe, Submodule.span_zero_singleton, Submodule.mem_bot] at hfJ
  exact hfJ

theorem idealNorm_divisorIdeal_eq_zero (W : PointSpace k K) {Ds : Set (Subalgebra k K)} {w : LocalSeminorm k K} {O : Subalgebra k K}
    (hO : O ∈ Ds) (hw : w.R = O) : idealNorm W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds) w = 0 := by
  apply le_antisymm
  · apply Real.sSup_nonpos
    rintro t ⟨R, -, hc, f, hf, rfl⟩
    have hRO : R ≤ O := hw ▸ hc.1
    have hfO := hf.2 O hO hRO
    have h1 : f ∈ w.R := by rw [hw]; exact hfO.1
    have h2 : ¬ IsUnitIn w.R f := by rw [hw]; exact hfO.2
    exact le_of_eq ((w.supp f h1).2 h2)
  · apply Real.sSup_nonneg
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact w.nonneg f

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨le_trans h2.1 h1.1, fun x hx => h1.2 (h2.2 hx)⟩

end

theorem min_pow_mul_le_exp_neg_one_mul {A B u : ℝ} (r : ℕ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (h : A ≤ u ∨ B ≤ u)
    (hur : u ^ r ≤ Real.exp (-1)) (b' : ℝ) (hb : 0 ≤ b') : min A B ^ r * b' ≤ Real.exp (-1) * b' := by
  apply mul_le_mul_of_nonneg_right _ hb
  refine le_trans (pow_le_pow_left₀ (le_min hA0 hB0) ?_ r) hur
  rcases h with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) h

theorem le_one_or_le_one_of_min_pow_mul_le {A B b' : ℝ} {r : ℕ} (h : min A B ^ r * b' ≤ b') (hr : 0 < r) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hb : 0 < b') : A ≤ 1 ∨ B ≤ 1 := by
  have h1 : min A B ^ r ≤ 1 := (mul_le_iff_le_one_left hb).1 h
  have h2 : min A B ≤ 1 := (pow_le_one_iff_of_nonneg (le_min hA0 hB0) (Nat.pos_iff_ne_zero.1 hr)).1 h1
  exact min_le_iff.1 h2

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrincipalityTransfer Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

theorem exists_isAdmissibleIdeal_levelQuotient (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) (_hF : IsAdmissibleFrame p true F) (Wa : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hWa : F.IsBlowupModel Wa)
    (a b c : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (ha : F.IsAdmissibleIdeal F.X a) (hb : F.IsAdmissibleIdeal F.X b) (hc : IsCoherentIdeal Wa c)
    (hcπ : IsCosupportedIn Wa c (pullback F.X F.π)) (r n₃ ν : ℕ) (hr : 0 < r) :
    ∃ a' b' : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X a' ∧ F.IsAdmissibleIdeal F.X b' ∧
      (∀ w ∈ F.normSphere, 0 < idealNorm F.X b' w ∧
        idealNorm F.X a' w = (min (idealNorm F.X a w / (Real.exp (-((n₃ : ℝ) / r)) * idealNorm F.X b w))
          (idealNorm Wa c w / Real.exp (-(ν : ℝ)))) ^ r * idealNorm F.X b' w) ∧
      ∀ R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, IsLocalSubalgebra R' → ∀ R ∈ Wa, Dominates R' R →
        IsPrincipalAt (pullback Wa (levelQuotientNum F.X a c r)) R' → IsPrincipalAt (pullback Wa (levelQuotientDen F.X F.π a b c r ν n₃)) R' →
        IsPrincipalAt (pullback F.X a') R' ∧ IsPrincipalAt (pullback F.X b') R' := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hP := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hCG : ExtensionByClosure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.extensionByClosure.{u} p
  have hBC : BlowupBlowupEqBlowupMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.blowupBlowupEqBlowupMul.{u} p
  have hPQ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.pullbackIsQIdeal.{u} p
  obtain ⟨hWv, -, hWmod, qπ, htube, -⟩ := hM.var (K := K) hWa
  have hXv := F.var
  have hOv : LiesOver Wa F.X := hWmod.1
  obtain ⟨Ja, hJa, hWaJ⟩ := id hWa
  have hWo : IsOpenSubspace Wa Wa := isOpenSubspace_self hWv
  have hXo : IsOpenSubspace F.X F.X := isOpenSubspace_self hXv
  have qA : F.IsAdmissibleIdeal Wa (pullback F.X a) := hPQ K 0 F Wa Wa a hWa hWo ha
  have qB : F.IsAdmissibleIdeal Wa (pullback F.X b) := hPQ K 0 F Wa Wa b hWa hWo hb
  have qJ : F.IsAdmissibleIdeal Wa (pullback F.X Ja) := hPQ K 0 F Wa Wa Ja hWa hWo hJa
  have qC : F.IsAdmissibleIdeal Wa c := ⟨hc, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G hc, hcπ⟩
  have qmul : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J → F.IsAdmissibleIdeal Wa (idealMul I J) :=
    fun h1 h2 => (hM.qops (K := K) hWa hWo h1 h2).1
  have qadd : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J → F.IsAdmissibleIdeal Wa (idealAdd I J) :=
    fun h1 h2 => (hM.qops (K := K) hWa hWo h1 h2).2.1
  have qpow : ∀ {I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → ∀ n, F.IsAdmissibleIdeal Wa (idealPow I n) :=
    fun h n => (hM.qops (K := K) hWa hWo h h).2.2.1 n
  have qNum : F.IsAdmissibleIdeal Wa (levelQuotientNum F.X a c r) := qmul (qpow qA r) (qpow qC r)
  have qDen : F.IsAdmissibleIdeal Wa (levelQuotientDen F.X F.π a b c r ν n₃) :=
    qadd (qmul (qpow qA r) (qpow qπ (r * ν))) (qmul (qpow qC r) (qmul (qpow qB r) (qpow qπ n₃)))
  obtain ⟨d₁, hd₁⟩ := hBC hXv hJa.1 (by rw [← hWaJ]; exact qNum.1)
  obtain ⟨d₂, hd₂⟩ := hBC hXv hJa.1 (by rw [← hWaJ]; exact qDen.1)
  have eN := (hd₁ (max d₁ d₂) (le_max_left _ _)).1
  have eD := (hd₂ (max d₁ d₂) (le_max_right _ _)).1
  rw [← hWaJ] at eN eD
  generalize max d₁ d₂ = d at eN eD
  have qN' := qmul (qpow qJ d) qNum
  have qD' := qmul (qpow qJ d) qDen
  have cN := hCG hXv hWv qN'.1
  have cD := hCG hXv hWv qD'.1
  have cos : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, IsCosupportedIn F.X J F.π → IsCosupportedIn F.X J (pullback F.X F.π) :=
    fun h R hR => by rw [hI.pull_self (K := K) hXv F.idl hR]; exact h R hR
  refine ⟨_, _, ⟨cN.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G cN.1, cos (cN.2.2.1 F.π F.idl qN'.2.2)⟩,
    ⟨cD.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G cD.1, cos (cD.2.2.1 F.π F.idl qD'.2.2)⟩, ?_, ?_⟩
  · intro w hw
    have hcen : ∃ R ∈ Wa, w.IsCentredAt R := by
      obtain ⟨R, ⟨hRW, hcR⟩, -⟩ := hM.centre (K := K) hWa hw.1
      exact ⟨R, hRW, hcR⟩
    have nm : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J →
        idealNorm Wa (idealMul I J) w = idealNorm Wa I w * idealNorm Wa J w :=
      fun h1 h2 => (hP.norm_ops (K := K) hWv h1.1 h2.1 hcen).1
    have na : ∀ {I J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → F.IsAdmissibleIdeal Wa J →
        idealNorm Wa (idealAdd I J) w = max (idealNorm Wa I w) (idealNorm Wa J w) :=
      fun h1 h2 => (hP.norm_ops (K := K) hWv h1.1 h2.1 hcen).2.1
    have np : ∀ {I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, F.IsAdmissibleIdeal Wa I → ∀ n, idealNorm Wa (idealPow I n) w = idealNorm Wa I w ^ n :=
      fun h n => (hP.norm_ops (K := K) hWv h.1 h.1 hcen).2.2.1 n
    have nX : ∀ {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, IsCoherentIdeal F.X J → idealNorm Wa (pullback F.X J) w = idealNorm F.X J w :=
      fun h => hP.norm_pull (K := K) hXv hWv hOv h hcen
    have eA : idealNorm F.X (extendByClosure Wa (idealMul (idealPow (pullback F.X Ja) d) (levelQuotientNum F.X a c r))) w =
        idealNorm Wa (pullback F.X Ja) w ^ d * (idealNorm F.X a w ^ r * idealNorm Wa c w ^ r) := by
      rw [← nX cN.1, idealNorm_congr eN w, nm (qpow qJ d) qNum, np qJ]
      unfold levelQuotientNum
      rw [nm (qpow qA r) (qpow qC r), np qA, np qC, nX ha.1]
    have eB : idealNorm F.X (extendByClosure Wa (idealMul (idealPow (pullback F.X Ja) d) (levelQuotientDen F.X F.π a b c r ν n₃))) w =
        idealNorm Wa (pullback F.X Ja) w ^ d * max (idealNorm F.X a w ^ r * Real.exp (-1) ^ (r * ν))
          (idealNorm Wa c w ^ r * (idealNorm F.X b w ^ r * Real.exp (-1) ^ n₃)) := by
      rw [← nX cD.1, idealNorm_congr eD w, nm (qpow qJ d) qDen, np qJ]
      unfold levelQuotientDen
      rw [na (qmul (qpow qA r) (qpow qπ (r * ν))) (qmul (qpow qC r) (qmul (qpow qB r) (qpow qπ n₃))),
        nm (qpow qA r) (qpow qπ (r * ν)), nm (qpow qC r) (qmul (qpow qB r) (qpow qπ n₃)),
        nm (qpow qB r) (qpow qπ n₃), np qA, np qπ, np qπ, np qC, np qB, nX ha.1, nX hb.1, nX F.idl, hw.2]
    have hXm : F.IsBlowupModel F.X := (hM.self (K := K) F).1
    have posA : 0 < idealNorm F.X a w := hM.pos (K := K) hXm hXo ha.1 ha.2.2 hw.1
    have posB : 0 < idealNorm F.X b w := hM.pos (K := K) hXm hXo hb.1 hb.2.2 hw.1
    have hwW : w ∈ F.tube Wa := by rw [htube]; exact hw.1
    have posC : 0 < idealNorm Wa c w := hM.pos (K := K) hWa hWo hc hcπ hwW
    have posJ : 0 < idealNorm Wa (pullback F.X Ja) w := hM.pos (K := K) hWa hWo qJ.1 qJ.2.2 hwW
    refine ⟨?_, ?_⟩
    · rw [eB]
      exact mul_pos (pow_pos posJ d) (lt_max_of_lt_left (mul_pos (pow_pos posA r) (pow_pos (Real.exp_pos _) _)))
    · rw [eA, eB]; exact mul_pow_eq_min_pow_mul_max d r n₃ ν posJ posA posB posC hr
  · intro R' hloc R0 hR0 hdR hNp hDp
    have hPJ : IsPrincipalAt (pullback F.X Ja) R0 := (hNb.var (K := K) hXv hJa.1).2.2.1 R0 (hWaJ ▸ hR0)
    exact ⟨isPrincipalAt_pullback_of_dominates hI hXv hWv hOv hR0 hloc hdR hPJ hNp eN,
      isPrincipalAt_pullback_of_dominates hI hXv hWv hOv hR0 hloc hdR hPJ hDp eD⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryMonomialGeneration

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ReducedDivisorIdealIsPrincipal : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
    IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W →
    (∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) (fun i => D i.succ) R) →
    (∀ R ∈ W, ∀ O ∈ D 0, ∀ O' ∈ D 0, O ≠ O' → ¬ (R ≤ O ∧ R ≤ O')) →
    ∀ R ∈ W, ∃ g ∈ R, g ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (D 0) R = spanIn R {g} ∧
      ∀ W' : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W' → ∀ S ∈ W', Dominates S R →
        Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D S ⊆ radicalIn S {g}

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
