import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FramesReturnOfLambdaHypotheses
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.AppendCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulSumPowIdealCoherence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

namespace RelativeIdealSpan

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private def idealComapSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R T)

private theorem mem_radicalIn_iff_mem_radical {R : Subalgebra k K} {T : Set K} (x : R) :
    (x : K) ∈ radicalIn R T ↔ x ∈ (idealComapSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    show Algebra.linearMap R K (x ^ n) ∈ Submodule.span R T
    have hn' : (x : K) ^ n ∈ Submodule.span R T := hn
    simpa using hn'
  · rintro ⟨n, hn⟩
    refine ⟨x.2, n, ?_⟩
    have hn' : Algebra.linearMap R K (x ^ n) ∈ Submodule.span R T := hn
    show (x : K) ^ n ∈ Submodule.span R T
    simpa using hn'

private theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) :
    spanIn R S ⊆ radicalIn R T := by
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero =>
    refine ⟨R.zero_mem, 1, ?_⟩
    rw [pow_one]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    exact (mem_radicalIn_iff_mem_radical ((⟨x, hx.1⟩ : R) + ⟨y, hy.1⟩)).2
      (Ideal.add_mem _ ((mem_radicalIn_iff_mem_radical ⟨x, hx.1⟩).1 hx) ((mem_radicalIn_iff_mem_radical ⟨y, hy.1⟩).1 hy))
  | smul a x _ hx =>
    exact (mem_radicalIn_iff_mem_radical (a * (⟨x, hx.1⟩ : R))).2 (Ideal.mul_mem_left _ a ((mem_radicalIn_iff_mem_radical ⟨x, hx.1⟩).1 hx))

private theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} :
    spanIn R T ⊆ spanIn R' T := by
  intro f hf
  have hf' : f ∈ Submodule.span R T := hf
  show f ∈ Submodule.span R' T
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : R') hx

private theorem radicalIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : radicalIn R T ⊆ radicalIn R' T :=
  fun _ ⟨hf, n, hn⟩ => ⟨h hf, n, spanIn_mono h hn⟩

private theorem mul_mem_integralClosureIdeal_spanIn_singleton {R : Subalgebra k K} {g : K} (lam : K) (hg : g ∈ integralClosureIdeal R (R : Set K)) :
    g * lam ∈ integralClosureIdeal R (spanIn R {lam}) := by
  obtain ⟨n, c, hn, hc, he⟩ := hg
  have hcR : ∀ i, c i ∈ R := by
    intro i
    have h1 : Submodule.span R (R : Set K) = 1 := by
      refine le_antisymm ?_ (Submodule.one_le.2 (Submodule.subset_span R.one_mem))
      rw [Submodule.span_le]
      intro x hx
      exact Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩
    have h2 := hc i
    rw [h1, one_pow] at h2
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 h2
    rw [← hr]
    exact r.2
  refine ⟨n, fun i => c i * lam ^ i, hn, fun i => ?_, ?_⟩
  · have hs : Submodule.span R (spanIn R {lam}) = Submodule.span R {lam} := Submodule.span_eq _
    rw [hs, Submodule.span_pow, Set.singleton_pow]
    exact Submodule.mem_span_singleton.2 ⟨⟨c i, hcR i⟩, rfl⟩
  · have hterm : ∀ i ∈ Finset.range n,
        c (n - i) * lam ^ (n - i) * (g * lam) ^ i = lam ^ n * (c (n - i) * g ^ i) := by
      intro i hi
      have hi' : i ≤ n := (Finset.mem_range.1 hi).le
      have hp : lam ^ n = lam ^ (n - i) * lam ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [hp, mul_pow]
      ring
    show (g * lam) ^ n + ∑ i ∈ Finset.range n, c (n - i) * lam ^ (n - i) * (g * lam) ^ i = 0
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, mul_comm (g ^ n), ← mul_add, he, mul_zero]

private theorem pullback_principalIdeal_of_dominates {W : BirationalSpace k K} {lam : K} {R R₁ : Subalgebra k K} (hR₁ : R₁ ∈ W)
    (hd : Dominates R R₁) : pullback W (principalIdeal lam) R = principalIdeal lam R := by
  apply Set.Subset.antisymm
  · show ((Submodule.span R {f | ∃ R₂ ∈ W, Dominates R R₂ ∧ f ∈ principalIdeal lam R₂} : Submodule R K) : Set K) ⊆
      ((Submodule.span R {lam} : Submodule R K) : Set K)
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro f ⟨R₂, -, hd₂, hf⟩
    exact spanIn_mono hd₂.1 hf
  · show ((Submodule.span R {lam} : Submodule R K) : Set K) ⊆
      ((Submodule.span R {f | ∃ R₂ ∈ W, Dominates R R₂ ∧ f ∈ principalIdeal lam R₂} : Submodule R K) : Set K)
    refine SetLike.coe_subset_coe.2 (Submodule.span_mono ?_)
    rintro f rfl
    exact ⟨R₁, hR₁, hd, Submodule.subset_span rfl⟩

private theorem isAdmissibleIdeal_congr {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (hq : F.IsAdmissibleIdeal W J) : F.IsAdmissibleIdeal W J' := by
  unfold TorusVarietyWithBoundary.IsAdmissibleIdeal IsCoherentIdeal TorusGrading.IsHomogeneousIdeal IsCosupportedIn at hq ⊢
  obtain ⟨h1, h2, h3⟩ := hq
  refine ⟨fun A hA hsub => ?_, fun A hA hinv hsub => ?_, fun R hR => ?_⟩
  · obtain ⟨S, hS1, hS2, hS3, hS4⟩ := h1 A hA hsub
    exact ⟨S, hS1, hS2, hS3, fun R hR => (h R (hsub hR)).symm.trans (hS4 R hR)⟩
  · obtain ⟨S, hS1, hS2, hS3⟩ := h2 A hA hinv hsub
    exact ⟨S, hS1, hS2, fun R hR => (h R (hsub hR)).symm.trans (hS3 R hR)⟩
  · rw [← h R hR]
    exact h3 R hR

private theorem stabilizesIdeal_congr {V W : BirationalSpace k K} {m : PresentationFamily V} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R)
    (hs : m.StabilizesIdeal W J) : m.StabilizesIdeal W J' := by
  intro R hR p hp f hf
  rw [← h R hR] at hf ⊢
  exact hs R hR p hp f hf

end

end RelativeIdealSpan

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.RelativeIdealSpan in
theorem nullExtensionFrameProperties_of_cubeProperties (hCF : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeProperties k) (hLF : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizationProperties k) (hAC : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound.AppendStableMemberPreservesCodimLE k)
    (hNormalizedBlowup : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.SpaceIsNormalizedBlowup k) (hV : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.VarietyProperties k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k)
    (hStrictlyStableIdealProperties : Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties k) : NullExtensionFrameProperties k := by
  intro e s δ D B M M₀ N₁ C i lam F' c'' hpp hne
  obtain ⟨sl, c', Nf, -, hloc, -, -, htor, hM, hNf⟩ := hne.loc
  have hcf := hCF B C i Unit (fun _ => lam) (fun _ => N₁) hne.cube
  have hlf := hLF C sl F' c' hloc
  have hmono : ∀ R' ∈ C.space, lam ∈ R' ∧ lam ≠ 0 ∧ C.F.π R' ⊆ radicalIn R' {lam} :=
    fun R' hR' => (hcf.2.2.2.2.2.1 ()).2 R' hR'
  have hStC : C.IsStable (principalIdeal lam) := (hcf.2.2.2.2.2.1 ()).1
  have hdom : ∀ R ∈ F'.X, ∃ R₁ ∈ C.space, Dominates R R₁ := by
    intro R hR
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hloc.op.1 hR
    exact ⟨R₁, hR₁, hd⟩
  have hpull : ∀ R ∈ F'.X, pullback C.space (principalIdeal lam) R = principalIdeal lam R := by
    intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := hdom R hR
    exact pullback_principalIdeal_of_dominates hR₁ hd
  have hone : LocalizedFrame.IsStable (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) :=
    Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure.isStable_unitIdeal hV hI hStrictlyStableIdealProperties _
  have hone2 : ∀ mm ∈ c''.M, mm.StabilizesIdeal F'.X (fun R => (R : Set C.K)) :=
    (show F'.IsAdmissibleIdeal F'.X _ ∧ ∀ mm ∈ c''.M, mm.StabilizesIdeal F'.X (fun R => (R : Set C.K)) from hone).2
  refine ⟨?_, ?_, ?_, hone⟩
  · intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := hdom R hR
    show lam ∈ R ∧ lam ≠ 0 ∧ pullback F'.X F'.π R ⊆ radicalIn R {lam}
    refine ⟨hd.1 (hmono R₁ hR₁).1, (hmono R₁ hR₁).2.1, spanIn_subset_radicalIn ?_⟩
    rintro f ⟨R₀, hR₀, hd₀, hf⟩
    rw [hloc.π_eq R₀ hR₀] at hf
    refine radicalIn_mono hd₀.1 (spanIn_subset_radicalIn ?_ hf)
    rintro g ⟨R₂, hR₂, hd₂, hg⟩
    exact radicalIn_mono hd₂.1 ((hmono R₂ hR₂).2.2 hg)
  · intro m hm
    show ∀ w ∈ F'.tube F'.X, c''.HasCodimLE F'.X w m
    intro w hw
    have hCm : C.HasCodimLE m := hcf.2.2.1 m hm
    have hc' := hlf.2.2.2.2.1 m hCm w hw
    have hopen : IsOpenIn F'.X F'.X := by
      refine ⟨subset_rfl, fun R hR => ?_⟩
      obtain ⟨⟨S, -, -, hch, hX⟩, -⟩ := F'.var
      have hR' := hR
      rw [hX] at hR'
      obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
      refine ⟨A, hch A hA, hRA, fun R' hR'' => ?_⟩
      rw [hX]
      exact Set.mem_iUnion₂.2 ⟨A, hA, hR''⟩
    exact hAC F' F'.X F'.X c' c'' Nf F'.X (hNormalizedBlowup C.K C.j F') hopen F'.inv (Or.inl rfl) htor hM w hw m hc'
  · have hStC' := hStC
    obtain ⟨hStCq, -⟩ := hStC'
    have hloc6 := (hlf.2.2.2.2.2.1 (principalIdeal lam) hStCq).2.1 hStC
    obtain ⟨hq6, hs6⟩ := hloc6
    show F'.IsAdmissibleIdeal F'.X (principalIdeal lam) ∧ ∀ mm ∈ c''.M, mm.StabilizesIdeal F'.X (principalIdeal lam)
    refine ⟨isAdmissibleIdeal_congr hpull hq6, ?_⟩
    intro mm hmm
    have hmm' := hmm
    rw [hM] at hmm'
    rcases List.mem_append.1 hmm' with hmm' | hmm'
    · exact stabilizesIdeal_congr hpull (hs6 mm hmm')
    · rw [List.mem_singleton] at hmm'
      have hst := hone2 mm hmm
      rw [hmm'] at hst ⊢
      intro R hR p hp f hf
      have hst' := hst R hR p hp
      obtain ⟨l, hpl, -⟩ := hp
      subst hpl
      have hfix : (Nf.p l).τ lam = MvPowerSeries.C lam := by
        have h := (Nf.p l).apply_radius
        rw [(hNf l).1.T_eq] at h
        exact h
      have hf' : f ∈ Submodule.span R {lam} := hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf'
      intro d
      have hrl : (r • lam : C.K) = (r : C.K) * lam := rfl
      rw [hrl, map_mul, hfix, coeff_mul_C]
      exact mul_mem_integralClosureIdeal_spanIn_singleton lam (hst' (r : C.K) r.2 d)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
