import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.SeparatedVarietyDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.RoundCompatibleOnOverlap
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem roundCompatibleOnOverlap_of_familyLemmas (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (_C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) : RoundCompatibleOnOverlap vk := by
  intro A B i T N s₀ V₀ C₀ c₀ J₀ c₀' s₁ V₁ C₁ c₁ J₁ c₁' hb₀ ha₀ hb₁ ha₁ ht₀ ht₁ σ hσ
  have var0 : IsSeparatedVariety C₀.X := C₀.var
  have var1 : IsSeparatedVariety C₁.X := C₁.var
  have hVV : IsOpenSubspace (V₀ ∩ V₁) (normalizedBlowup A.variety s₀) := L.var.inter hb₀.op hb₁.op
  set O : ModelSpace vk B.K := {z | z ∈ C₁.X ∧ z ∈ C₀.X ∧ ∃ y ∈ V₀ ∩ V₁, Dominates z (y.map (i.restrictScalars vk.integer))} with hO
  have hO₁ : IsOpenSubspace O C₁.X := isOpenSubspace_setOf_mem_dominates_map L i var1 hb₀.loc.op hVV
  have hO₀ : IsOpenSubspace O C₀.X := by
    have h := isOpenSubspace_setOf_mem_dominates_map L i var0 hb₁.loc.op hVV
    have e : O = {z | z ∈ C₀.X ∧ z ∈ C₁.X ∧ ∃ y ∈ V₀ ∩ V₁, Dominates z (y.map (i.restrictScalars vk.integer))} := by
      ext z; simp only [hO, Set.mem_ofPred_eq]; tauto
    rw [e]; exact h
  have htop : Dominates (⊤ : Subalgebra vk.integer B.K) ((⊤ : Subalgebra vk.integer A.K).map (i.restrictScalars vk.integer)) := by
    apply BallPresentationCoeffsIndependent.dominates_map_of_dominates_comap
    refine ⟨fun x _ => Algebra.mem_top, ?_⟩
    rintro f ⟨-, hf⟩
    exact ⟨Algebra.mem_top, fun hu => hf ⟨Algebra.mem_top, hu.2.1, Algebra.mem_top⟩⟩
  have hne : O.Nonempty := ⟨⊤, L.var.top var1, L.var.top var0, ⊤, ⟨ht₀, ht₁⟩, htop⟩
  have varO : IsSeparatedVariety O := L.var.openVar B.K O C₁.X var1 hO₁ hne
  have hInv : IsStable c₀' C₀.X σ := ⟨hσ.1.1, hσ.1.2.1, hσ.2⟩
  have hEqv := (FC.chainProperties.isEquivariant_and_isEquivariant_blowup c₀' var0 C₀.inv hInv).1
  have hJ : IsStrictlyStable c₀' C₀.X (CommutativeAlgebra.integralClosureIdeal σ) := (FC.stability.icl_rad c₀' var0 C₀.inv hEqv hInv).1
  obtain ⟨m₀, hM₀, hm₀⟩ := ha₀
  obtain ⟨m₁, hM₁, hm₁⟩ := ha₁
  have htor : c₁'.tor = c₀'.tor :=
    FC.tor.congr (hb₁.loc.G_eq ▸ c₁'.isTor) (hb₀.loc.G_eq ▸ c₀'.isTor)
  have hT : ∀ z ∈ C₀.X, T ∈ z := by
    intro z hz
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hb₀.loc.op.1 hz
    exact hd.1 ((Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hb₀.cube).2.2.2.2.2.1 () |>.2 R hR).1
  have hSO : IsStrictlyStable c₁' O (CommutativeAlgebra.integralClosureIdeal σ) := by
    refine ⟨isCoherentIdealSheaf_of_subset hJ.1 (fun z hz => hz.2.1), ?_⟩
    intro R hR p hp
    have hR0 : R ∈ C₀.X := hR.2.1
    have hR1 : R ∈ C₁.X := hR.1
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · rw [htor]; exact hJ.2 R hR0 _ (Or.inl rfl)
    · rw [hM₁] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨mB, hmB, hBm⟩ := exists_of_forall₂_of_mem_right hb₁.loc.lifts hm
        obtain ⟨m', hm', hBm'⟩ := exists_of_forall₂_of_mem_left hb₀.loc.lifts hmB
        have hp' : p ∈ m'.presentationsAt R := by rw [hBm' R hR0, ← hBm R hR1]; exact hpm
        exact hJ.2 R hR0 p (Or.inr ⟨m', by rw [hM₀]; exact List.mem_append_left _ hm', hp'⟩)
      · rw [List.mem_singleton] at hm
        subst hm
        obtain ⟨p₀, hp₀⟩ := FC.chainProperties.at_ne m₀ var0 hR0
        have hk₀ := hJ.2 R hR0 p₀ (Or.inr ⟨m₀, by rw [hM₀]; simp, hp₀⟩)
        have hsp : ((Submodule.span R (CommutativeAlgebra.integralClosureIdeal σ R) : Submodule R B.K) : Set B.K) = CommutativeAlgebra.integralClosureIdeal σ R :=
          L.icl.span.1
        have hbs := ballPresentationStabilityIndependent_of_familyLemmas L FC A B i T N s₀ s₁ V₀ V₁ R p₀ p hb₀.cube hb₀.st.1 hb₁.st.1 hb₀.op.1
          hb₁.op.1 (hT R hR0) (isLocalSubalgebra_of_mem_of_isSeparatedVariety L var0 hR0) hR.2.2 (hm₀ R hR0 p₀ hp₀) (hm₁ R hR1 p hpm)
          (Submodule.span R (CommutativeAlgebra.integralClosureIdeal σ R))
        intro f hf
        have h := hbs (fun g hg => by
          have hg' : g ∈ CommutativeAlgebra.integralClosureIdeal σ R := by rw [← hsp]; exact hg
          rw [hsp]; exact hk₀ g hg') f (Submodule.subset_span hf)
        rwa [hsp] at h
  have hτS : IsStrictlyStable c₁' C₁.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom O (CommutativeAlgebra.integralClosureIdeal σ)) := FC.stability.close c₁' var1 C₁.inv varO hSO
  obtain ⟨⟨hτI, hτG, hτst⟩, -⟩ := (FC.stability.sinv c₁' var1 C₁.inv).1 hτS
  have hcg := L.closeGen var1 varO hSO.1
  have hπI : IsCoherentIdealSheaf C₁.X (pullback C₁.X C₁.π) := ((L.model.var (L.model.self C₁).1).2.2.2.1).1
  have hpull : ∀ R ∈ O, pullback C₁.X (pullback C₁.X C₁.π) R = pullback C₀.X C₀.π R := by
    intro R hR
    rw [pullback_eq_span_of_mem L var1 hR.1, pullback_eq_span_of_mem L var1 hR.1, span_span, pullback_eq_span_of_mem L var0 hR.2.1,
      hb₁.loc.π_eq R hR.1, hb₀.loc.π_eq R hR.2.1]
  have hcos : IsCosupportedIn O (CommutativeAlgebra.integralClosureIdeal σ) (pullback C₁.X (pullback C₁.X C₁.π)) := by
    intro R hR
    rw [hpull R hR]
    refine (hσ.1.2.2 R hR.2.1).trans (radical_subset_of_subset_span ?_)
    intro f hf
    exact Submodule.subset_span (L.icl.span.2.2.1 (Submodule.subset_span hf))
  have hτ : c₁'.IsStableIdeal C₁.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom O (CommutativeAlgebra.integralClosureIdeal σ)) := ⟨⟨hτI, hτG, hcg.2.2.1 _ hπI hcos⟩, hτst⟩
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom O (CommutativeAlgebra.integralClosureIdeal σ), hτ, ?_⟩
  rintro z ⟨hz0, hz1⟩ ⟨y, hy, hdy⟩ u hu R
  have hzO : z ∈ O := ⟨hz1, hz0, y, hy, hdy⟩
  have hcz : u.HasCenter z := by
    obtain ⟨-, -, R', hR', hc⟩ := hu
    rw [Set.mem_singleton_iff] at hR'
    rwa [hR'] at hc
  have hn1 := (L.normalizedBlowup_properties.res var1 hτI hO₁).1
  have hn0 := (L.normalizedBlowup_properties.res var0 hσ.1.1 hO₀).1
  have hicl : normalizedBlowup O σ = normalizedBlowup O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom O (CommutativeAlgebra.integralClosureIdeal σ)) :=
    L.nbl2.icl varO (isCoherentIdealSheaf_of_subset hσ.1.1 fun z hz => hz.2.1) (isCoherentIdealSheaf_of_subset hτI fun z hz => hz.1) (fun R hR => by
      rw [hcg.2.1 R hR]
      exact (L.icl.span.2.2.2).symm)
  constructor
  · rintro ⟨hR, hc⟩
    have hd : Dominates R z := by
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
      have e : R₁ = z := L.valuation_point.cen_uniq var1 hR₁ hz1 (hasCenter_of_dominates hc hd) hcz
      rwa [e] at hd
    have hR' : R ∈ normalizedBlowup O (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom O (CommutativeAlgebra.integralClosureIdeal σ)) := by rw [hn1]; exact ⟨hR, z, hzO, hd⟩
    rw [← hicl, hn0] at hR'
    exact ⟨hR'.1, hc⟩
  · rintro ⟨hR, hc⟩
    have hd : Dominates R z := by
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
      have e : R₁ = z := L.valuation_point.cen_uniq var0 hR₁ hz0 (hasCenter_of_dominates hc hd) hcz
      rwa [e] at hd
    have hR' : R ∈ normalizedBlowup O σ := by rw [hn0]; exact ⟨hR, z, hzO, hd⟩
    rw [hicl, hn1] at hR'
    exact ⟨hR'.1, hc⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
