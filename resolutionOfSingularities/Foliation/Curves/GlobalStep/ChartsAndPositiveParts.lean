import Foliation.Curves.GlobalStep.SeparationSetup
import Foliation.Curves.GlobalStep.IdealExtensionToModel

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalSubalgebra R :=
  ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 h).1

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 h).2.1

theorem spec_nonempty_of_isChart {A : Subalgebra k K} (hA : IsAffineChart A) : (spec A).Nonempty :=
  ⟨⊤, (ChartProperties.subalgebraSpectrumProperties k).top hA.2.1⟩

theorem isCoherentIdeal_of_eq_empty {V : Model k K} (hV : V = ∅) (J : IdealSheaf k K) : IsCoherentIdeal V J := by
  intro A hA hAV
  exfalso
  obtain ⟨R, hR⟩ := spec_nonempty_of_isChart hA
  have := hAV hR
  rw [hV] at this
  exact this

theorem isVariety_of_isOpenIn {V W : Model k K} (hW : IsNormalVariety W) (hV : IsOpenSubspace V W) (hne : V.Nonempty) : IsNormalVariety V :=
  (ChartProperties.normalVarietyProperties k).openVar K V W hW hV hne

theorem inorm_nonneg (V : Model k K) (J : IdealSheaf k K) (w : SeminormPoint k K) : 0 ≤ idealNorm V J w := by
  unfold idealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  exact w.nonneg f

end

theorem mulIdeal_comm {k K : Type u} [Field k] [Field K] [Algebra k K] (I J : IdealSheaf k K) : mulIdeal I J = mulIdeal J I := by
  funext R
  unfold mulIdeal
  congr 1
  ext f
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, mul_comm _ _⟩

theorem exists_bound_negLogIdealNorm_on_tube {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) {W' V : Model k K}
    (hB : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W') {c : IdealSheaf k K} (hc : IsCoherentIdeal V c) (hcc : IsCosupportedIn V c (pullback W β)) :
    ∃ B : ℕ, ∀ w ∈ tube W β V, negLogIdealNorm V c w.pt ≤ B := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨J, hJ, rfl⟩ := hB
  obtain ⟨dd₀, h⟩ := idealExtensionFromOpenToBModel k K D X W β hX hF J hJ V hV c hc hcc
  obtain ⟨hJ'B, -, -, -, -, hprod⟩ := h dd₀ le_rfl
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨B, hBd⟩ := FrameOfVariety.negLogIdealNormOnLocus_bounded hWv hβ hJ'B
  refine ⟨B, fun w hw => ?_⟩
  have e := hprod w hw
  have pJ := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hWv hβ hJ w
  have pJ' := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hWv hβ hJ'B w
  have lJ := FrameOfVariety.inorm_le_one hWv hβ (FrameOfVariety.isModel_ofVariety_self hWv hβ) hJ.1 w
  have hc0 : 0 < idealNorm V c w.pt := by
    rcases (inorm_nonneg V c w.pt).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at e; linarith
  have hlog := congrArg Real.log e
  rw [Real.log_mul hc0.ne' (pow_ne_zero _ pJ.ne'), Real.log_pow] at hlog
  have hl : Real.log (idealNorm W J w.pt) ≤ 0 := Real.log_nonpos pJ.le lJ
  have hb := (hBd w).2
  unfold negLogIdealNormOnLocus negLogIdealNorm at hb
  unfold negLogIdealNorm
  have : (0 : ℝ) ≤ (dd₀ : ℝ) := Nat.cast_nonneg _
  nlinarith

end Foliation.Curves.GlobalStep.GluingBlowupData

namespace Foliation.Curves.GlobalStep.GluingBlowupData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem posPart_eq_pull_subset {W W' V : Model k K} (hW : IsNormalVariety W) (hO : LiesOver W' W) (hVW' : V ⊆ W') {β : IdealSheaf k K}
    {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) :
    effectiveLocus W p V = {R | R ∈ V ∧ pullback W p.J₁ R ⊆ pullback W p.J₂ R} := by
  ext R
  constructor
  · rintro ⟨hR, q, ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩, hq⟩
    refine ⟨hR, ?_⟩
    rw [he1, he2]
    unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro y hy
    rw [Set.mem_singleton_iff.1 hy, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨e₁ / e₂, hq⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show e₁ / e₂ * e₂ = e₁
    field_simp
  · rintro ⟨hR, hsub⟩
    obtain ⟨R₀, hR₀, hd⟩ := hO R (hVW' hR)
    obtain ⟨e₁, he1⟩ := (hs.2 R hR).1
    obtain ⟨e₂, he2⟩ := (hs.2 R hR).2
    have h1 : e₁ ≠ 0 := pull_generator_ne_zero hW hs.1.1.1 hR₀ hd he1
    have h2 : e₂ ≠ 0 := pull_generator_ne_zero hW hs.1.2.1.1 hR₀ hd he2
    refine ⟨hR, e₁ / e₂, ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩, ?_⟩
    have : e₁ ∈ pullback W p.J₂ R := hsub (he1 ▸ mem_spanIn_singleton_self R e₁)
    rw [he2] at this
    unfold spanIn at this
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at this
    obtain ⟨r, hr⟩ := this
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    rw [← hr]
    field_simp
    exact r.2

theorem isOpenIn_posPart {W W' V : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    (hV : IsOpenSubspace V W') {β : IdealSheaf k K} {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) : IsOpenSubspace (effectiveLocus W p V) W' := by
  rw [posPart_eq_pull_subset hW hO hV.1 hs]
  have hI1 : IsCoherentIdeal W' (pullback W p.J₁) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hW') hO hs.1.1.1).1
  have hI2 : IsCoherentIdeal W' (pullback W p.J₂) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hW') hO hs.1.2.1.1).1
  have hU := ((ChartProperties.idealSheafAxioms k).le_open (isOpenIn_self hW') hI1 hI2).1
  have := (ChartProperties.normalVarietyProperties k).inter hV hU
  convert this using 1
  ext R
  constructor
  · rintro ⟨hR, hs'⟩; exact ⟨hR, hV.1 hR, hs'⟩
  · rintro ⟨hR, -, hs'⟩; exact ⟨hR, hs'⟩

theorem posPart_subset (W : Model k K) (p : IdealQuotientPresentation k K) (V : Model k K) : effectiveLocus W p V ⊆ V := fun _ h => h.1

open scoped Pointwise in

theorem powIdeal_pull_eq_spanIn {V : Model k K} (hV : IsNormalVariety V) (a : IdealSheaf k K) {R R' : Subalgebra k K} (hR : R ∈ V)
    (hR' : IsLocalSubalgebra R') (hd : Dominates R' R) (M : ℕ) :
    powIdeal (pullback V a) M R' = spanIn R' (powIdeal a M R) := by
  unfold powIdeal
  rw [pull_eq_spanIn hV a hR hR' hd]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Submodule.span_pow]
  have := Seeing.spanIn_spanIn_of_le hd.1 ((a R : Set K) ^ M)
  unfold spanIn at this
  exact this.symm

end

end Foliation.Curves.GlobalStep.GluingBlowupData
