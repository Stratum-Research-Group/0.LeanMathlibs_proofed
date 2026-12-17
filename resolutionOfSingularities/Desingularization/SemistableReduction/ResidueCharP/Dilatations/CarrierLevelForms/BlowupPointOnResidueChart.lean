import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImageNormality
import Desingularization.SemistableReduction.SncBlowups.IdealAgreement
open scoped NNReal Pointwise

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def PreimageIdealGeneratedBySections (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g), VerticalSetting X.A X.L X.𝔰 X.G X.Y X.ξ X.φ → IsResidueMap X.L X.ξ X.ρ → ∀ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ X.Y → O ≤ X.ξ →
    ∀ J' : Desingularization.LogRegularModels.IdealSheaf kk X.K', Desingularization.LogRegularModels.IsCoherentIdeal (normalizedResidueSpace X.Y X.ρ) J' →
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn O (preimageIdeal X.Y X.ρ J') {x | x ∈ O ∧ ∀ h : x ∈ X.ξ, X.ρ ⟨x, h⟩ ∈ Desingularization.SemistableReduction.BirationalAlgebra.sections (X.normalizationChart O) J'}

theorem le_normalization {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] (A : Subalgebra vk.integer K) :
    A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := by
  intro x hx
  have : IsIntegral A (algebraMap A K ⟨x, hx⟩) := isIntegral_algebraMap
  exact Algebra.subset_adjoin this

section
variable {R₀ Kx K'x : Type u} [CommRing R₀] [Field Kx] [Algebra R₀ Kx] [Field K'x] {ξ : Subalgebra R₀ Kx} (ρ : ξ →+* K'x)
theorem residueMap_congr {a b : Kx} (ha : a ∈ ξ) (hb : b ∈ ξ) (e : a = b) : ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ := by subst e; rfl
theorem residueMap_mk_mul {a b : Kx} (ha : a ∈ ξ) (hb : b ∈ ξ) : ρ ⟨a * b, ξ.mul_mem ha hb⟩ = ρ ⟨a, ha⟩ * ρ ⟨b, hb⟩ := map_mul ρ ⟨a, ha⟩ ⟨b, hb⟩
theorem residueMap_mk_add {a b : Kx} (ha : a ∈ ξ) (hb : b ∈ ξ) : ρ ⟨a + b, ξ.add_mem ha hb⟩ = ρ ⟨a, ha⟩ + ρ ⟨b, hb⟩ := map_add ρ ⟨a, ha⟩ ⟨b, hb⟩
end

set_option maxHeartbeats 1000000 in
theorem blowupPointOnChart_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hRC : ResidueChartSpec g) (hPG : PreimageIdealGeneratedBySections g) : BlowupPointOnChart g := by
  intro X D hD hX O f hP t s d S hcond hts hd hSf hS hNP P hs hdd hPA hRO
  obtain ⟨s₀, d₀, e, R, R', j⟩ := P
  simp only at hs hdd
  subst hs hdd
  have hB' := hB X.L.toDiscreteSubfieldOver
  have hρ := hX.res
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aI := ChartAxioms.integralClosureAxioms kk
  have aId := ChartAxioms.idealSheafAxioms kk
  have aN := ChartAxioms.normalizedBlowupChartDescription kk
  have aN2 := ChartAxioms.normalizedBlowupProperties kk
  obtain ⟨huq, h2⟩ := hRC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ hX.set hX.res
  obtain ⟨hloc, hAc, hAsp⟩ := h2 O hP.ch hP.sub hP.le
  obtain ⟨-, hAX⟩ := hP.isAffineChart_normalizationChart_and_spec_subset hRC hX
  have hfξ : f ∈ X.ξ := hP.le hP.mem
  have hξO : X.ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O := hB'.spec_iff.2 ⟨(hB'.spec_iff.1 (hX.set.op.2 X.ξ hX.set.memY).choose_spec.2.1).1, hloc⟩
  have hfU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ f := by
    have h1 := hX.set.unit
    rw [hP.gen X.ξ hξO] at h1
    exact VerticalResolutionHypotheses.isUnitIn_of_one_mem_span hfξ h1
  set fb : X.K' := X.ρ ⟨f, hfξ⟩ with hfb
  have hfb0 : fb ≠ 0 := (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).2 hfU
  have hgs0 : fb ^ s₀ ≠ 0 := pow_ne_zero _ hfb0
  set A := X.normalizationChart O with hAdef
  have hOA : imageSubalgebra X.ρ O ≤ A := Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.le_normalize _
  have hfbO : fb ∈ imageSubalgebra X.ρ O := VerticalResolutionHypotheses.mem_imageSubalgebra _ hP.mem
  have hπ : ∀ R'' ∈ Desingularization.LogRegularModels.spec A, X.F'.π R'' = Desingularization.LogRegularModels.spanIn R'' {fb} := by
    intro R'' hR''
    obtain ⟨-, R₁, hR₁, hb⟩ := (hAsp R'').1 hR''
    have hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'' := (aB.spec_iff.1 hR'').1
    rw [hX.resV.π_eq R'' (hAX hR'')]
    exact VerticalResolutionHypotheses.residueIdeal_eq_spanIn_singleton_of_eq_span (fun R₂ h => huq R'' R₂ R₁ hl h hb) hb X.φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR₁ hP.mem) (hP.gen R₁ hR₁)
  set J' : Desingularization.LogRegularModels.IdealSheaf kk X.K' := Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal X.F'.π s₀) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) d₀)) with hJ'def
  have loc : ∀ z, ∀ R'' ∈ Desingularization.LogRegularModels.spec A, (z ∈ J' R'' ↔ z / fb ^ s₀ ∈ Desingularization.LogRegularModels.integralClosureIdeal R'' (S ^ d₀)) := by
    intro z R'' hR''
    show z ∈ Desingularization.LogRegularModels.integralClosureIdeal R'' (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal X.F'.π s₀) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) d₀) R'') ↔ _
    rw [Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mulIdeal_eq_spanIn_mul (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.powIdeal_eq_spanIn_pow (hπ R'' hR'') s₀) (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.powIdeal_eq_spanIn_pow (hS.2 R'' hR'') d₀), aI.span.2.1, Set.singleton_pow]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.mem_integralClosure_singleton_mul_iff aI hgs0
  have key : ∀ z ∈ A, (z ∈ Desingularization.SemistableReduction.BirationalAlgebra.sections A J' ↔ z / fb ^ s₀ ∈ Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d₀ : Submodule A X.K') : Set X.K')) := by
    intro z hz
    rw [Submodule.span_pow]
    show _ ↔ z / fb ^ s₀ ∈ Desingularization.LogRegularModels.integralClosureIdeal A (Desingularization.LogRegularModels.spanIn A (S ^ d₀))
    rw [aI.span.2.1]
    constructor
    · rintro ⟨-, hall⟩; exact Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.mem_integralClosure_of_forall_mem_spec aB aI fun R'' hR'' => (loc z R'' hR'').1 (hall R'' hR'')
    · intro h; exact ⟨hz, fun R'' hR'' => (loc z R'' hR'').2 (Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.mem_integralClosure_of_le aI (Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.le_of_mem_spec hR'') h)⟩
  set M : Set X.K' := Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d₀ : Submodule A X.K') : Set X.K') with hMdef
  have hMsp : Desingularization.LogRegularModels.spanIn A M = M := aI.span.1
  have hMadd : ∀ u ∈ M, ∀ v ∈ M, u + v ∈ M := by
    intro u hu v hv
    rw [← hMsp] at hu hv ⊢
    exact Submodule.add_mem _ hu hv
  have hMsmul : ∀ c ∈ A, ∀ u ∈ M, c * u ∈ M := by
    intro c hc u hu
    rw [← hMsp] at hu ⊢
    exact Submodule.smul_mem _ (⟨c, hc⟩ : A) hu
  have hAnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal A := hAc.2.2
  have hMA : M ⊆ A := by
    intro u hu
    have hSd : ((Submodule.span A S ^ d₀ : Submodule A X.K') : Set X.K') ⊆ A := by
      intro y hy
      have h1 : (Submodule.span A S : Submodule A X.K') ≤ 1 :=
        Submodule.span_le.2 fun x hx => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_one_of_mem (hS.1 hx)
      exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_of_mem_one (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.pow_le_one_of_le_one h1 d₀ hy)
    exact (aI.sub hAnorm hSd hu).1
  have hJ'I : Desingularization.LogRegularModels.IsCoherentIdeal (normalizedResidueSpace X.Y X.ρ) J' := by
    rw [← hX.resV.X_eq]
    have hπI := X.F'.idl
    have haI : Desingularization.LogRegularModels.IsCoherentIdeal X.F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) := aI.idl hX.st.1.1
    exact aI.idl (aId.ops ((aId.ops hπI hπI).2.2.1 s₀) ((aId.ops haI haI).2.2.1 d₀)).1
  have hJ0 := hPG X hX.set hρ O hP.ch hP.sub hP.le J' hJ'I
  set 𝒥 : Set X.L.FormField := {x | x ∈ O ∧ ∀ h : x ∈ X.ξ, X.ρ ⟨x, h⟩ ∈ Desingularization.SemistableReduction.BirationalAlgebra.sections A J'} with h𝒥def
  have h𝒥iff : ∀ x (hx : x ∈ O), (x ∈ 𝒥 ↔ X.ρ ⟨x, hP.le hx⟩ / fb ^ s₀ ∈ M) := by
    intro x hx
    constructor
    · rintro ⟨-, h⟩; exact (key _ (hOA (VerticalResolutionHypotheses.mem_imageSubalgebra _ hx))).1 (h _)
    · intro h; exact ⟨hx, fun h' => (key _ (hOA (VerticalResolutionHypotheses.mem_imageSubalgebra _ hx))).2 h⟩
  have h𝒥O : 𝒥 ⊆ O := fun x hx => hx.1
  have h𝒥span : ∀ y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O 𝒥, y ∈ 𝒥 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      refine (h𝒥iff 0 O.zero_mem).2 ?_
      have : X.ρ ⟨0, hP.le O.zero_mem⟩ = 0 := map_zero X.ρ
      rw [this, zero_div, ← hMsp]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      have hxO := h𝒥O ihx
      have hyO := h𝒥O ihy
      refine (h𝒥iff _ (O.add_mem hxO hyO)).2 ?_
      have : X.ρ ⟨x + y, hP.le (O.add_mem hxO hyO)⟩ = X.ρ ⟨x, hP.le hxO⟩ + X.ρ ⟨y, hP.le hyO⟩ := by rw [← RingHom.map_add]; rfl
      rw [this, add_div]
      exact hMadd _ ((h𝒥iff x hxO).1 ihx) _ ((h𝒥iff y hyO).1 ihy)
    | smul r x hx ihx =>
      have hxO := h𝒥O ihx
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine (h𝒥iff _ (O.mul_mem r.2 hxO)).2 ?_
      have : X.ρ ⟨r * x, hP.le (O.mul_mem r.2 hxO)⟩ = X.ρ ⟨r, hP.le r.2⟩ * X.ρ ⟨x, hP.le hxO⟩ := by rw [← map_mul]; rfl
      rw [this, mul_div_assoc]
      exact hMsmul _ (hOA (VerticalResolutionHypotheses.mem_imageSubalgebra _ r.2)) _ ((h𝒥iff x hxO).1 ihx)
  have hJ0R : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R 𝒥 = dilatationBaseIdeal X.Y X.ρ X.F'.π X.a s₀ d₀ R := (hJ0.2 R hRO).symm
  have hlocOR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R := (hB'.spec_iff.1 hRO).2
  have hRloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := (hB'.spec_iff.1 hRO).1
  have hR'loc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R' := (hB'.spec_iff.1 hPA.sp).1
  set P : LocalData X := ⟨s₀, d₀, e, R, R', j⟩ with hPdef
  have hB0R' : P.dilatedAlgebra D.monomialLevelList ≤ R' := (le_normalization _).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hPA.sp)
  have hO'R' : P.blowupChartAlgebra ≤ R' := ((le_adjoin _ _).trans (le_adjoin _ _)).trans hB0R'
  have hRO' : R ≤ P.blowupChartAlgebra := le_adjoin _ _
  have hA'R' : P.unitFractionAlgebra ≤ R' := centerOn_le hO'R'
  have hO'A' : P.blowupChartAlgebra ≤ P.unitFractionAlgebra := le_centerOn _ _
  have hA'ξ : P.unitFractionAlgebra ≤ X.ξ := hA'R'.trans hPA.le
  have hO'ξ : P.blowupChartAlgebra ≤ X.ξ := hO'A'.trans hA'ξ
  have hRξ : R ≤ X.ξ := hRO'.trans hO'ξ
  have hOR : O ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRO
  have hjJ : j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R 𝒥 := by rw [hJ0R]; exact hPA.jmem
  obtain ⟨b, hbO, hbU, hbj⟩ := (hB'.span_loc hlocOR).1 hjJ
  have hbj𝒥 : b * j ∈ 𝒥 := h𝒥span _ hbj
  have hjξ : j ∈ X.ξ := hPA.ju.1
  have hbξ : b ∈ X.ξ := hP.le hbO
  have hbjξ : b * j ∈ X.ξ := X.ξ.mul_mem hbξ hjξ
  have hbUξ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ b := VerticalResolutionHypotheses.valuationRing_isUnitIn_mono hRξ hbU
  set z₁ : X.K' := X.ρ ⟨b * j, hbjξ⟩ with hz₁
  have hρbj : z₁ = X.ρ ⟨b, hbξ⟩ * X.ρ ⟨j, hjξ⟩ := by rw [hz₁, ← map_mul]; rfl
  have hρb0 : X.ρ ⟨b, hbξ⟩ ≠ 0 := (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).2 hbUξ
  have hρj0 : X.ρ ⟨j, hjξ⟩ ≠ 0 := (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).2 hPA.ju
  have hz₁0 : z₁ ≠ 0 := by rw [hρbj]; exact mul_ne_zero hρb0 hρj0
  have hz₁M : z₁ / fb ^ s₀ ∈ M := (h𝒥iff _ (h𝒥O hbj𝒥)).1 hbj𝒥
  have hgM : ∀ h ∈ M, fb ^ s₀ * h ∈ imageSubalgebra X.ρ O := by
    intro h hh
    have h1 : fb ^ (s₀ - 1 - t) * h ∈ A := A.mul_mem (A.pow_mem (hOA hfbO) _) (hMA hh)
    have h2 := hcond fb ⟨hfξ, rfl⟩ _ h1
    have e : fb ^ s₀ * h = fb * (fb ^ t * (fb ^ (s₀ - 1 - t) * h)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add]
      congr 2
      omega
    rw [e]; exact Subalgebra.mul_mem _ hfbO h2
  set T : Subalgebra kk X.K' := imageSubalgebra X.ρ P.unitFractionAlgebra with hTdef
  have hA'loc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra P.unitFractionAlgebra := isLocalSubalgebra_centerOn hR'loc hO'R'
  have hTloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hx
    rcases hA'loc (w : X.L.FormField) hw with h | h
    · left; exact VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hA'ξ h
    · right
      have h1 := VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hA'ξ h
      have e : X.ρ ⟨1 - (w : X.L.FormField), hA'ξ h.1⟩ = 1 - X.ρ w := by rw [← map_one X.ρ, ← RingHom.map_sub]; rfl
      rw [e] at h1; exact h1
  set E : Subalgebra kk X.K' := Algebra.adjoin kk (((imageSubalgebra X.ρ O : Subalgebra kk X.K') : Set X.K') ∪ (fun h => fb ^ s₀ * h / z₁) '' M) with hEdef
  have hOE : imageSubalgebra X.ρ O ≤ E := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hRξ' : ∀ x ∈ P.blowupChartAlgebra, x ∈ X.ξ := fun x hx => hO'ξ hx
  have hL : ∀ p ∈ P.blowupChartAlgebra, ∃ c ∈ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R c ∧ ∀ h : c * p ∈ X.ξ, X.ρ ⟨c * p, h⟩ ∈ E := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨y, hy, rfl⟩
      · obtain ⟨a, haO, c, hcO, hcU, rfl⟩ := hlocOR.2 x hx
        refine ⟨c, hcO, hcU, fun h => ?_⟩
        have e : X.ρ ⟨c * (a / c), h⟩ = X.ρ ⟨a, hP.le haO⟩ := congrArg X.ρ (Subtype.ext (mul_div_cancel₀ _ hcU.2.1))
        rw [e]; exact hOE (VerticalResolutionHypotheses.mem_imageSubalgebra _ haO)
      · have hy' : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R 𝒥 := by rw [hJ0R]; exact hy
        obtain ⟨c, hcO, hcU, hcy⟩ := (hB'.span_loc hlocOR).1 hy'
        have hcy𝒥 := h𝒥span _ hcy
        have hcyO := h𝒥O hcy𝒥
        have hcyM := (h𝒥iff _ hcyO).1 hcy𝒥
        refine ⟨c, hcO, hcU, fun h => ?_⟩
        have e1 : X.ρ ⟨c * y, hP.le hcyO⟩ = X.ρ ⟨c * (y / j), h⟩ * X.ρ ⟨j, hjξ⟩ := by
          rw [← residueMap_mk_mul X.ρ h hjξ]
          exact residueMap_congr X.ρ _ _ (by rw [mul_assoc, div_mul_cancel₀ _ hPA.ju.2.1])
        have e2 : X.ρ ⟨c * (y / j), h⟩ = X.ρ ⟨b, hbξ⟩ * (fb ^ s₀ * (X.ρ ⟨c * y, hP.le hcyO⟩ / fb ^ s₀) / z₁) := by
          rw [hρbj, e1]; field_simp
        rw [e2]
        exact E.mul_mem (hOE (VerticalResolutionHypotheses.mem_imageSubalgebra _ hbO)) (Algebra.subset_adjoin (Or.inr ⟨_, hcyM, rfl⟩))
    | algebraMap r =>
      refine ⟨1, O.one_mem, VerticalResolutionHypotheses.isUnitIn_one R, fun h => ?_⟩
      exact hOE (VerticalResolutionHypotheses.mem_imageSubalgebra ⟨_, h⟩ (O.mul_mem O.one_mem (O.algebraMap_mem r)))
    | add x y hx hy ihx ihy =>
      obtain ⟨c₁, hc₁O, hc₁U, hc₁⟩ := ihx
      obtain ⟨c₂, hc₂O, hc₂U, hc₂⟩ := ihy
      have hxξ := hRξ' x hx
      have hyξ := hRξ' y hy
      have hc₁ξ := hP.le hc₁O
      have hc₂ξ := hP.le hc₂O
      refine ⟨c₁ * c₂, O.mul_mem hc₁O hc₂O, VerticalResolutionHypotheses.valuationRing_isUnitIn_mul hc₁U hc₂U, fun h => ?_⟩
      have e : X.ρ ⟨c₁ * c₂ * (x + y), h⟩ = X.ρ ⟨c₂, hc₂ξ⟩ * X.ρ ⟨c₁ * x, X.ξ.mul_mem hc₁ξ hxξ⟩ + X.ρ ⟨c₁, hc₁ξ⟩ * X.ρ ⟨c₂ * y, X.ξ.mul_mem hc₂ξ hyξ⟩ := by
        rw [← residueMap_mk_mul X.ρ hc₂ξ (X.ξ.mul_mem hc₁ξ hxξ), ← residueMap_mk_mul X.ρ hc₁ξ (X.ξ.mul_mem hc₂ξ hyξ), ← residueMap_mk_add X.ρ]
        exact residueMap_congr X.ρ _ _ (by ring)
      rw [e]
      exact E.add_mem (E.mul_mem (hOE (VerticalResolutionHypotheses.mem_imageSubalgebra _ hc₂O)) (hc₁ _)) (E.mul_mem (hOE (VerticalResolutionHypotheses.mem_imageSubalgebra _ hc₁O)) (hc₂ _))
    | mul x y hx hy ihx ihy =>
      obtain ⟨c₁, hc₁O, hc₁U, hc₁⟩ := ihx
      obtain ⟨c₂, hc₂O, hc₂U, hc₂⟩ := ihy
      have hxξ := hRξ' x hx
      have hyξ := hRξ' y hy
      have hc₁ξ := hP.le hc₁O
      have hc₂ξ := hP.le hc₂O
      refine ⟨c₁ * c₂, O.mul_mem hc₁O hc₂O, VerticalResolutionHypotheses.valuationRing_isUnitIn_mul hc₁U hc₂U, fun h => ?_⟩
      have e : X.ρ ⟨c₁ * c₂ * (x * y), h⟩ = X.ρ ⟨c₁ * x, X.ξ.mul_mem hc₁ξ hxξ⟩ * X.ρ ⟨c₂ * y, X.ξ.mul_mem hc₂ξ hyξ⟩ := by
        rw [← residueMap_mk_mul X.ρ (X.ξ.mul_mem hc₁ξ hxξ) (X.ξ.mul_mem hc₂ξ hyξ)]
        exact residueMap_congr X.ρ _ _ (by ring)
      rw [e]
      exact E.mul_mem (hc₁ _) (hc₂ _)
  have hImageLeTarget : imageSubalgebra X.ρ O ≤ T := VerticalResolutionHypotheses.imageSubalgebra_mono (hOR.trans (hRO'.trans hO'A'))
  have hGT : ∀ h ∈ M, fb ^ s₀ * h / z₁ ∈ T := by
    intro h hh
    obtain ⟨x, hxO, hxe⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ (hgM h hh)
    have hx𝒥 : (x : X.L.FormField) ∈ 𝒥 := (h𝒥iff _ hxO).2 (by
      have e : X.ρ ⟨(x : X.L.FormField), hP.le hxO⟩ = fb ^ s₀ * h := hxe
      rw [e, mul_div_cancel_left₀ _ hgs0]; exact hh)
    have hxJ0 : (x : X.L.FormField) ∈ P.baseIdealAt := by
      show (x : X.L.FormField) ∈ dilatationBaseIdeal X.Y X.ρ X.F'.π X.a s₀ d₀ R
      rw [← hJ0R]; exact Submodule.subset_span hx𝒥
    have hxj : (x : X.L.FormField) / j ∈ P.blowupChartAlgebra := subset_adjoin _ _ ⟨_, hxJ0, rfl⟩
    have hbinv : b⁻¹ ∈ P.unitFractionAlgebra := hO'A' (hRO' hbU.2.2)
    have hmem : b⁻¹ * ((x : X.L.FormField) / j) ∈ P.unitFractionAlgebra := P.unitFractionAlgebra.mul_mem hbinv (hO'A' hxj)
    have e : X.ρ ⟨b⁻¹ * ((x : X.L.FormField) / j), hA'ξ hmem⟩ = fb ^ s₀ * h / z₁ := by
      rw [← hxe, hρbj, eq_div_iff (mul_ne_zero hρb0 hρj0), ← residueMap_mk_mul X.ρ hbξ hjξ, ← residueMap_mk_mul X.ρ (hA'ξ hmem) hbjξ]
      exact residueMap_congr X.ρ _ _ (by field_simp [hbU.2.1, hPA.ju.2.1]; try exact mul_div_cancel_right₀ _ hPA.ju.2.1)
    rw [← e]; exact VerticalResolutionHypotheses.mem_imageSubalgebra _ hmem
  have hET : E ≤ T := Algebra.adjoin_le (Set.union_subset hImageLeTarget (by rintro _ ⟨h, hh, rfl⟩; exact hGT h hh))
  have hEloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf E T := by
    refine ⟨hET, fun x hx => ?_⟩
    obtain ⟨w, hw, rfl⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hx
    obtain ⟨p, hp, q, hq, hqU, hpq⟩ := (mem_centerOn_iff hR'loc hO'R').1 hw
    obtain ⟨c₁, hc₁O, hc₁U, hc₁⟩ := hL p hp
    obtain ⟨c₂, hc₂O, hc₂U, hc₂⟩ := hL q hq
    have hpξ := hRξ' p hp
    have hqξ := hRξ' q hq
    have hc₁ξ := hP.le hc₁O
    have hc₂ξ := hP.le hc₂O
    have hmem : c₁ * (c₂ * q) ∈ P.unitFractionAlgebra := P.unitFractionAlgebra.mul_mem (hO'A' (hRO' (hOR hc₁O))) (P.unitFractionAlgebra.mul_mem (hO'A' (hRO' (hOR hc₂O))) (hO'A' hq))
    have hRR' : R ≤ R' := hRO'.trans hO'R'
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (c₁ * (c₂ * q)) := VerticalResolutionHypotheses.valuationRing_isUnitIn_mul (VerticalResolutionHypotheses.valuationRing_isUnitIn_mono hRR' hc₁U) (VerticalResolutionHypotheses.valuationRing_isUnitIn_mul (VerticalResolutionHypotheses.valuationRing_isUnitIn_mono hRR' hc₂U) hqU)
    have hUA := (isUnitIn_centerOn_iff hR'loc hO'R' hmem).2 hU
    have hUT := VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hA'ξ hUA
    have e : X.ρ ⟨c₁ * (c₂ * q), hA'ξ hUA.1⟩ = X.ρ ⟨c₁, hc₁ξ⟩ * X.ρ ⟨c₂ * q, X.ξ.mul_mem hc₂ξ hqξ⟩ := residueMap_mk_mul X.ρ hc₁ξ _
    rw [e] at hUT
    refine ⟨X.ρ ⟨c₂, hc₂ξ⟩ * X.ρ ⟨c₁ * p, X.ξ.mul_mem hc₁ξ hpξ⟩, E.mul_mem (hOE (VerticalResolutionHypotheses.mem_imageSubalgebra _ hc₂O)) (hc₁ _),
      X.ρ ⟨c₁, hc₁ξ⟩ * X.ρ ⟨c₂ * q, X.ξ.mul_mem hc₂ξ hqξ⟩, E.mul_mem (hOE (VerticalResolutionHypotheses.mem_imageSubalgebra _ hc₁O)) (hc₂ _), hUT, ?_⟩
    rw [eq_div_iff hUT.2.1, ← residueMap_mk_mul X.ρ hc₂ξ (X.ξ.mul_mem hc₁ξ hpξ), ← residueMap_mk_mul X.ρ hc₁ξ (X.ξ.mul_mem hc₂ξ hqξ)]
    have ew : X.ρ w = X.ρ ⟨(w : X.L.FormField), w.2⟩ := rfl
    rw [ew, ← residueMap_mk_mul X.ρ w.2 (X.ξ.mul_mem hc₁ξ (X.ξ.mul_mem hc₂ξ hqξ))]
    exact residueMap_congr X.ρ _ _ (by rw [hpq]; field_simp [hqU.2.1])
  obtain ⟨a', ha'S, ha'0, hTsp, hTu⟩ := ChartAxioms.blowupIdentification kk (imageSubalgebra X.ρ O) A T S (fb ^ s₀) z₁ d₀ hOA hSf hS.1 hd hgs0 hz₁0 hNP hgM hz₁M hTloc hEloc
  have haI : Desingularization.LogRegularModels.IsCoherentIdeal X.F'.X X.a := hX.st.1.1
  have hT1 := ((aN.charts X.F'.var hAX hS).2 ⟨a', ha'S, ha'0, hTsp⟩).1
  have hnbl : Desingularization.LogRegularModels.normalizedBlowup X.F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) = Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a :=
    aN2.icl X.F'.var (aI.idl haI) haI fun R _ => (aI.span (R := R) (I := X.a R)).2.2.2
  rw [hnbl] at hT1
  have hblcT : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a' ≤ T := Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.le_of_mem_spec hTsp
  have hadjT : Algebra.adjoin kk ((A : Set X.K') ∪ (fun f => f / a') '' S) ≤ T := (Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.le_normalize _).trans hblcT
  have hAT : A ≤ T := fun x hx => hadjT (Algebra.subset_adjoin (Or.inl hx))
  obtain ⟨R'', ⟨hR''sp, hdom⟩, -⟩ := aB.centre hTloc hAT
  have hR''X := hAX hR''sp
  have hpull : Desingularization.LogRegularModels.pullback X.F'.X X.F'.π T = Desingularization.LogRegularModels.spanIn T {fb} := by
    rw [aId.pull_at X.F'.var hR''X hTloc hdom, hπ R'' hR''sp, Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn_of_le hdom.1]
  set z : X.K' := X.ρ ⟨j, hjξ⟩ with hzdef
  have hzT : z ∈ T := VerticalResolutionHypotheses.mem_imageSubalgebra _ (hO'A' (hRO' hPA.jmem.1))
  have hz1z : z₁ = X.ρ ⟨b, hbξ⟩ * z := hρbj
  have hρbT : Desingularization.LogRegularModels.IsUnitIn T (X.ρ ⟨b, hbξ⟩) := VerticalResolutionHypotheses.isUnitIn_mono (VerticalResolutionHypotheses.imageSubalgebra_mono (hRO'.trans hO'A')) (VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hRξ hbU)
  have ha'T : a' ∈ T := hAT (hS.1 ha'S)
  have hfbT : fb ∈ T := hImageLeTarget hfbO
  set v : X.K' := fb ^ s₀ * a' ^ d₀ / z₁ with hvdef
  refine ⟨hT1, z, ⟨hjξ, rfl⟩, ⟨hzT, hρj0, ?_⟩, ?_⟩
  · rw [hpull]
    have hfbR : fb ∈ Desingularization.LogRegularModels.pullback X.F'.X X.F'.π R'' := by
      rw [aId.pull_self X.F'.var X.F'.idl hR''X, hπ R'' hR''sp]; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hX.st.1.2.2 R'' hR''X hfbR
    have h1 : Desingularization.LogRegularModels.spanIn R'' (X.a R'') ⊆ Desingularization.LogRegularModels.spanIn R'' S := by
      rw [← hS.2 R'' hR''sp]
      intro x hx
      exact aI.span.2.2.1 hx
    have h2 : Desingularization.LogRegularModels.spanIn R'' S ⊆ Desingularization.LogRegularModels.spanIn T {a'} := by
      refine Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le hdom.1 ?_
      intro x hx
      have hq : x / a' ∈ T := hadjT (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
      refine Submodule.mem_span_singleton.2 ⟨⟨x / a', hq⟩, ?_⟩
      show x / a' * a' = x
      rw [div_mul_cancel₀ _ ha'0]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h2 (h1 hn))
    have hcv : Desingularization.LogRegularModels.IsUnitIn T v := hTu
    have key2 : fb ^ (s₀ + n * d₀) ∈ Desingularization.LogRegularModels.spanIn T {z} := by
      refine Submodule.mem_span_singleton.2 ⟨⟨v * X.ρ ⟨b, hbξ⟩ * (c : X.K') ^ d₀, T.mul_mem (T.mul_mem hcv.1 hρbT.1) (T.pow_mem c.2 _)⟩, ?_⟩
      have hc' : (c : X.K') * a' = fb ^ n := hc
      show v * X.ρ ⟨b, hbξ⟩ * (c : X.K') ^ d₀ * z = fb ^ (s₀ + n * d₀)
      rw [hvdef, pow_add, pow_mul, ← hc', hz1z]
      field_simp
      ring
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine ⟨T.mul_mem y.2 hfbT, s₀ + n * d₀, ?_⟩
    show ((y : X.K') * fb) ^ (s₀ + n * d₀) ∈ Desingularization.LogRegularModels.spanIn T {z}
    rw [mul_pow]
    exact Submodule.smul_mem _ (⟨(y : X.K') ^ (s₀ + n * d₀), T.pow_mem y.2 _⟩ : T) key2
  · rw [hpull]
    have hv0 : v ≠ 0 := hTu.2.1
    refine Submodule.mem_span_singleton.2 ⟨⟨fb ^ (s₀ - 1) * a' ^ d₀ * v⁻¹ * (X.ρ ⟨b, hbξ⟩)⁻¹,
      T.mul_mem (T.mul_mem (T.mul_mem (T.pow_mem hfbT _) (T.pow_mem ha'T _)) hTu.2.2) hρbT.2.2⟩, ?_⟩
    show fb ^ (s₀ - 1) * a' ^ d₀ * v⁻¹ * (X.ρ ⟨b, hbξ⟩)⁻¹ * fb = z
    have hs1 : fb ^ (s₀ - 1) * fb = fb ^ s₀ := by rw [← pow_succ]; congr 1; omega
    have hz : z = z₁ / X.ρ ⟨b, hbξ⟩ := by rw [hz1z]; field_simp
    rw [hz, hvdef]
    field_simp
    rw [← hs1]

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
