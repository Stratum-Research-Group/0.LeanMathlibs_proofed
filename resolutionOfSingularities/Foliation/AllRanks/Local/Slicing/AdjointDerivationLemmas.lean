import Foliation.AllRanks.Local.Slicing.FlatSectionsDerivationModule
import Foliation.AllRanks.Local.Slicing.SliceLemmaParts
import Foliation.AllRanks.Local.Slicing.DerivationExtendCompletion
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.SliceExistence
import Foliation.AllRanks.Local.Slicing.GradedLogDerivations
import Foliation.AllRanks.Local.Slicing.TangentMapsIndEtale
import Foliation.AllRanks.Local.Slicing.SliceDerivationsGenerate

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

theorem derivation_finset_sum_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*} (s : Finset ι)
    (Y : ι → Derivation R A A) (f : A) : (∑ i ∈ s, Y i) f = ∑ i ∈ s, Y i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

section Setting

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem isNoetherianRing_chartRing_of_isHenselizationAtOrigin {C : RationalChart D} (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsNoetherianRing C.R := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let _ : Algebra C.κ C.R := (coefficientFieldHom C hk).toAlgebra
  have : CharZero C.κ := charZero_coefficientField
  have hHA : Statement.IsHenselizationAtOrigin C.κ C.R C.vars := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : C.R →+* B => g z) this
  exact CodimOne.Local.isNoetherianRing_of_isHenselizationAtOrigin C.vars hHA

variable {n ρ : ℕ} {cmp : P.chart.R →+* ChartCompletion P.chart}

theorem completion_image_ut_mem_varsIdeal (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth) :
    uth ∈ varsIdeal (ChartVars P.chart) P.chart.κ := by
  obtain ⟨hk, hHL, hy, hspan, -⟩ := hP.1.isOfRationalType.1.isHenselizationAtOrigin
  haveI := hHL
  have hutR : P.sliceElement ∈ P.chart.R := ut_mem_R P hP
  have hutm : (⟨P.sliceElement, hutR⟩ : P.chart.R) ∈ maximalIdeal P.chart.R := ut_mem_maximalIdeal P hP
  obtain ⟨hut', huthe⟩ := hu
  have h1 := chartMaximalIdeal_pow_le_comap_isCompletionMap hc 1 (by rw [pow_one, chartMaximalIdeal, hspan]; exact hutm)
  rw [Ideal.mem_comap, pow_one] at h1
  rw [← huthe]; exact h1

theorem completionFlow_map_add_map_mul_and_derivation (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth) :
    (∀ f g, completionFlow Vh uth (f + g) = completionFlow Vh uth f + completionFlow Vh uth g) ∧
    (∀ f g, completionFlow Vh uth (f * g) = completionFlow Vh uth f * completionFlow Vh uth g) ∧
    (∀ f, Vh (completionFlow Vh uth f) = 0) ∧ (∀ f, completionFlow Vh uth f - f ∈ Ideal.span {uth}) ∧
    (∀ f, Vh f = 0 → completionFlow Vh uth f = f) ∧ (∀ f, completionFlow Vh uth f = 0 ↔ f ∈ Ideal.span {uth}) ∧
    (∀ f, Vh f = 0 → ∀ N : ℕ, ∃ z : P.chart.R, completionFlow Vh uth (cmp z) - f ∈ chartCompletionMaxIdeal P.chart ^ N) ∧
    (∀ f (N : ℕ), f - ∑ j ∈ Finset.range N,
      MvPowerSeries.C ((Nat.factorial j : P.chart.κ))⁻¹ * completionFlow Vh uth ((⇑Vh)^[j] f) * uth ^ j ∈ Ideal.span {uth} ^ N) ∧
    Vh uth = 1 := by
  obtain ⟨hS, hP1, h1, h1R, hComp, hSl⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale h1 h1R hComp P.sliceCoefficient P.sliceExponent hSl
  obtain ⟨-, h4⟩ := h5.2.2.2 cmp hc
  obtain ⟨⟨hadd, hmul, -, -, hVΦ, hsub, hid, hker, -, hdense⟩, ⟨htay, -, hVu⟩, -, -⟩ := h4 Vh hVh uth hu
  exact ⟨hadd, hmul, hVΦ, hsub, hid, hker, hdense, htay, hVu⟩

theorem exists_isCompletionDerivationExtension_of_mapsTo_chartRing (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) {θ : Derivation k E E} (hθ : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R) :
    ∃ Y, IsCompletionDerivationExtension P.chart cmp θ Y := by
  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hP.1.isOfRationalType.1.isHenselizationAtOrigin
  exact ⟨chartCompletionDerivation P.chart hH.1 hH hc hθ, isCompletionDerivationExtension_chartCompletionDerivation hH.1 hH hc hθ⟩

theorem isCompletionDerivationExtension_unique_of_holds (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) {θ : Derivation k E E} (hθ : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R)
    {Y₁ Y₂ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h₁ : IsCompletionDerivationExtension P.chart cmp θ Y₁) (h₂ : IsCompletionDerivationExtension P.chart cmp θ Y₂) :
    Y₁ = Y₂ :=
  isCompletionDerivationExtension_unique (hk := hP.1.isOfRationalType.1.isHenselizationAtOrigin.1) (hc := hc) (hV := hθ) _ _ h₁ h₂

omit [CharZero k] in

theorem isCompletionDerivationExtension_lie {θ₁ θ₂ : Derivation k E E} (h₁R : ∀ s ∈ P.chart.R, θ₁ s ∈ P.chart.R) (h₂R : ∀ s ∈ P.chart.R, θ₂ s ∈ P.chart.R)
    {Y₁ Y₂ : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (h₁ : IsCompletionDerivationExtension P.chart cmp θ₁ Y₁) (h₂ : IsCompletionDerivationExtension P.chart cmp θ₂ Y₂) :
    IsCompletionDerivationExtension P.chart cmp ⁅θ₁, θ₂⁆ ⁅Y₁, Y₂⁆ := by
  intro z h
  rw [Derivation.commutator_apply, h₂ z (h₂R _ z.2), h₁ z (h₁R _ z.2), h₁ _ (h₁R _ (h₂R _ z.2)),
    h₂ _ (h₂R _ (h₁R _ z.2)), ← map_sub]
  congr 1

omit [CharZero k] in

theorem isCompletionDerivationExtension_sum_smul {m : ℕ} (b : Fin m → P.chart.R) (ζ : Fin m → Derivation k E E) (hζ : ∀ i, ∀ s ∈ P.chart.R, ζ i s ∈ P.chart.R)
    (W : Fin m → Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (hW : ∀ i, IsCompletionDerivationExtension P.chart cmp (ζ i) (W i)) :
    IsCompletionDerivationExtension P.chart cmp (∑ i, ((b i : P.chart.R) : E) • ζ i) (∑ i, cmp (b i) • W i) := by
  intro z h
  rw [derivation_finset_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have e : ∀ i, cmp (b i) * W i (cmp z) = cmp (b i * ⟨ζ i z, hζ i _ z.2⟩) := fun i => by
    rw [hW i z (hζ i _ z.2), map_mul]
  simp only [e]
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul]
  push_cast
  rfl

end Setting

section Stab

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ} {cmp : P.chart.R →+* ChartCompletion P.chart}

def iteratedAdDerivation (j : ℕ) (θ : Derivation k E E) : Derivation k E E := (fun X => ⁅P.normalizedDerivation, X⁆)^[j] θ

theorem iteratedAdDerivation_succ (j : ℕ) (θ : Derivation k E E) : iteratedAdDerivation P (j + 1) θ = ⁅P.normalizedDerivation, iteratedAdDerivation P j θ⁆ :=
  Function.iterate_succ_apply' _ _ _

theorem iteratedAdDerivation_mem_sliceTangentDerivations (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hθ : θ ∈ P.sliceTangentDerivations) : ∀ j, iteratedAdDerivation P j θ ∈ P.sliceTangentDerivations
  | 0 => hθ
  | j + 1 => by rw [iteratedAdDerivation_succ]; exact lie_V_mem_sliceTangentDerivations P hP _ (iteratedAdDerivation_mem_sliceTangentDerivations hP θ hθ j)

theorem sliceTangentDerivations_apply_mem_chartRing (hP : P.IsAdmissible n ρ) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R :=
  (foliationLogDerivations_subset_chartFoliationLogDerivations P hP hθ.1).2.1

omit [CharZero k] in
theorem sliceTangentDerivations_apply_mem_scaledBoundaryNormalization {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) : ∀ s ∈ scaledBoundaryNormalization P.chart P.boundaryScale, θ s ∈ scaledBoundaryNormalization P.chart P.boundaryScale :=
  hθ.1.2.1

theorem exists_frame_eval_injective_extendedFoliation (hP : P.IsAdmissible n ρ) :
    ∃ f : Fin ρ → E, (∀ j, f j ∈ D.A) ∧ ∀ Δ ∈ extendedFoliation D.K D.F, (∀ j, Δ (f j) = 0) → Δ = 0 := by
  obtain ⟨θs, -, -, hspan, f, hfA, Mi, -, hrec⟩ := exists_degreeZero_frame_extendedFoliation P hP
  refine ⟨f, hfA, fun Δ hΔ h0 => ?_⟩
  obtain ⟨a, rfl⟩ := hspan Δ hΔ
  have ha : ∀ i, a i = 0 := by
    intro i
    rw [← hrec a i]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := h0 j
    rw [derivation_finset_sum_apply] at h
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [h, MulZeroClass.zero_mul]
  simp [ha]

theorem exists_iteratedAdDerivation_succ_eq_sum_lower (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hθ : θ ∈ P.sliceTangentDerivations) :
    ∃ (m : ℕ) (c : Fin (m + 1) → P.chart.R),
      iteratedAdDerivation P (m + 1) θ = ∑ j : Fin (m + 1), ((c j : P.chart.R) : E) • iteratedAdDerivation P j θ := by
  classical
  obtain ⟨f, hfA, hinj⟩ := exists_frame_eval_injective_extendedFoliation P hP
  haveI : IsNoetherianRing P.chart.R := isNoetherianRing_chartRing_of_isHenselizationAtOrigin hP.1.isOfRationalType.1.isHenselizationAtOrigin
  have hmem : ∀ j i, iteratedAdDerivation P j θ (f i) ∈ P.chart.R := fun j i =>
    scaledBoundaryNormalization_le_R P hP (sliceTangentDerivations_apply_mem_scaledBoundaryNormalization P (iteratedAdDerivation_mem_sliceTangentDerivations P hP θ hθ j) _ (mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP (hfA i))))
  let v : ℕ → (Fin ρ → P.chart.R) := fun j i => ⟨iteratedAdDerivation P j θ (f i), hmem j i⟩
  let N : ℕ →o Submodule P.chart.R (Fin ρ → P.chart.R) :=
    ⟨fun J => Submodule.span P.chart.R (v '' Set.Iio J),
      fun a b hab => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hab))⟩
  obtain ⟨m, hm⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) N
  have hv : v (m + 1) ∈ N (m + 1) := by
    have h2 : v (m + 1) ∈ N (m + 2) := Submodule.subset_span ⟨m + 1, by simp, rfl⟩
    rw [← hm (m + 2) (by omega), hm (m + 1) (by omega)] at h2
    exact h2
  have himg : v '' Set.Iio (m + 1) = Set.range (fun j : Fin (m + 1) => v j) := by
    ext x; constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩
  have hv' : v (m + 1) ∈ Submodule.span P.chart.R (Set.range (fun j : Fin (m + 1) => v j)) := by
    rw [← himg]; exact hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv'
  refine ⟨m, c, ?_⟩
  apply sub_eq_zero.mp
  apply hinj
  · exact Submodule.sub_mem _ (iteratedAdDerivation_mem_sliceTangentDerivations P hP θ hθ _).1.1
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (iteratedAdDerivation_mem_sliceTangentDerivations P hP θ hθ _).1.1)
  · intro i
    have h := congrArg (fun w : Fin ρ → P.chart.R => ((w i : P.chart.R) : E)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    push_cast at h
    rw [Derivation.sub_apply, derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [sub_eq_zero]
    exact h.symm

theorem isCompletionDerivationExtension_of_mem_sliceTangentDerivations_mem_span_flat (hP : P.IsAdmissible n ρ) (hc : IsCompletionMap P.chart cmp) {Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)}
    (hVh : IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh) {uth : ChartCompletion P.chart} (hu : IsCompletionImage P.chart cmp P.sliceElement uth)
    {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) {Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)} (hY : IsCompletionDerivationExtension P.chart cmp θ Y) :
    Y ∈ Submodule.span (ChartCompletion P.chart) (P.flowInvariantDerivations cmp Vh) ∧ ∃ Y0 ∈ P.flowInvariantDerivations cmp Vh, ∀ f, Y0 f - Y f ∈ Ideal.span {uth} := by
  classical
  obtain ⟨m, c, hmc⟩ := exists_iteratedAdDerivation_succ_eq_sum_lower P hP θ hθ
  have hT : ∀ j, iteratedAdDerivation P j θ ∈ P.sliceTangentDerivations := iteratedAdDerivation_mem_sliceTangentDerivations P hP θ hθ
  have hTR : ∀ j, ∀ s ∈ P.chart.R, iteratedAdDerivation P j θ s ∈ P.chart.R := fun j => sliceTangentDerivations_apply_mem_chartRing P hP (hT j)
  have hex : ∀ j, ∃ W, IsCompletionDerivationExtension P.chart cmp (iteratedAdDerivation P j θ) W := fun j => exists_isCompletionDerivationExtension_of_mapsTo_chartRing P hP hc (hTR j)
  choose W hW using hex
  let Θ : Fin (m + 1) → Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart) := fun j => W j
  have hVR : ∀ s ∈ P.chart.R, P.normalizedDerivation s ∈ P.chart.R := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.1.1
  have hlie : ∀ j, ⁅Vh, W j⁆ = W (j + 1) := fun j =>
    isCompletionDerivationExtension_unique_of_holds P hP hc (hTR (j + 1)) (by rw [iteratedAdDerivation_succ]; exact isCompletionDerivationExtension_lie P hVR (hTR j) hVh (hW j)) (hW (j + 1))
  have hlast : W (m + 1) = ∑ j : Fin (m + 1), cmp (c j) • W j := by
    apply isCompletionDerivationExtension_unique_of_holds P hP hc (hTR (m + 1)) (hW (m + 1))
    rw [hmc]; exact isCompletionDerivationExtension_sum_smul P c (fun j => iteratedAdDerivation P j θ) (fun j => hTR j) (fun j => W j) (fun j => hW j)
  have hst : ∀ i, ⁅Vh, Θ i⁆ ∈ Submodule.span (ChartCompletion P.chart) (Set.range Θ) := by
    intro i
    show ⁅Vh, W i⁆ ∈ _
    rw [hlie]
    by_cases hi : (i : ℕ) + 1 < m + 1
    · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, hi⟩, rfl⟩
    · have e : (i : ℕ) + 1 = m + 1 := by omega
      rw [e, hlast]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfacts := completionFlow_map_add_map_mul_and_derivation P hP hc hVh hu
  obtain ⟨h1, Y0, hY0s, hY0f, hY0c⟩ :=
    mem_span_flat_derivations_of_lie_mem_span (completion_image_ut_mem_varsIdeal P hP hc hu) hfacts.2.2.2.2.2.2.2.2 Θ hst ⟨0, by omega⟩
  have hΘ0 : Θ ⟨0, by omega⟩ = Y := isCompletionDerivationExtension_unique_of_holds P hP hc (hTR 0) (hW 0) hY
  have hsub : ∀ Y', Y' ∈ Submodule.span (ChartCompletion P.chart) (Set.range Θ) → Y' ∈ P.completedSliceTangentDerivations cmp := by
    intro Y' hY'
    refine (Submodule.span_le.mpr ?_) hY'
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨iteratedAdDerivation P j θ, hT j, hW j⟩
  refine ⟨?_, Y0, ⟨hsub Y0 hY0s, hY0f⟩, ?_⟩
  · rw [← hΘ0]
    refine Submodule.span_mono ?_ h1
    rintro Y' ⟨hY's, hY'f⟩
    exact ⟨hsub Y' hY's, hY'f⟩
  · intro f; rw [← hΘ0]; exact hY0c f

end Stab

end Foliation.AllRanks.Local.Slicing
