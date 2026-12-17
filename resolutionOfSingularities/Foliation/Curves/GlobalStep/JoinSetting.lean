import Foliation.Curves.GlobalStep.BoundaryValuationSpace
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.InvertibleIdealsInvariant

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

structure JoinDatum (k K : Type u) [Field k] [Field K] [Algebra k K] where
  D : Derivation k K K
  X : Model k K
  W : Model k K
  β : IdealSheaf k K
  J₀ : IdealSheaf k K
  J₁ : IdealSheaf k K
  V₀ : Model k K
  V₁ : Model k K
  m : ℕ
  xGood : HasCoherentNonGoodLocus D X
  isFrameA : IsFrame D X W β
  isFrameSupportedIdeal_J₀ : IsFrameSupportedIdeal W β J₀
  isFrameSupportedIdeal_J₁ : IsFrameSupportedIdeal W β J₁
  isPreGood_V₀ : IsPreGood D X (normalizedBlowup W J₀) V₀
  isPreGood_V₁ : IsPreGood D X (normalizedBlowup W J₁) V₁
  sees_V₀ : SeesPresentation W β V₀ (frameIdealPresentation β)
  sees_V₁ : SeesPresentation W β V₁ (frameIdealPresentation β)
  m_pos : 0 < m
  exists_isDeltaLocalEquation_V₀ : ∀ R ∈ V₀, ∃ G : K, IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R G
  exists_isDeltaLocalEquation_V₁ : ∀ R ∈ V₁, ∃ G : K, IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R G

namespace JoinDatum
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (d : JoinDatum k K)

def swap : JoinDatum k K where
  D := d.D
  X := d.X
  W := d.W
  β := d.β
  J₀ := d.J₁
  J₁ := d.J₀
  V₀ := d.V₁
  V₁ := d.V₀
  m := d.m
  xGood := d.xGood
  isFrameA := d.isFrameA
  isFrameSupportedIdeal_J₀ := d.isFrameSupportedIdeal_J₁
  isFrameSupportedIdeal_J₁ := d.isFrameSupportedIdeal_J₀
  isPreGood_V₀ := d.isPreGood_V₁
  isPreGood_V₁ := d.isPreGood_V₀
  sees_V₀ := d.sees_V₁
  sees_V₁ := d.sees_V₀
  m_pos := d.m_pos
  exists_isDeltaLocalEquation_V₀ := d.exists_isDeltaLocalEquation_V₁
  exists_isDeltaLocalEquation_V₁ := d.exists_isDeltaLocalEquation_V₀

def blowup₀ : Model k K := normalizedBlowup d.W d.J₀

def blowup₁ : Model k K := normalizedBlowup d.W d.J₁

def joinBlowup : Model k K := normalizedBlowup d.W (mulIdeal d.J₀ d.J₁)

def joinOpen : Model k K := GlobalStep.joinOpen d.W d.J₀ d.J₁ d.V₀ d.V₁

noncomputable def pointBelow₀ (R : Subalgebra k K) : Subalgebra k K :=
  open Classical in if h : ∃ R₀ ∈ d.V₀, Dominates R R₀ then h.choose else R

noncomputable def localEq₀ (R : Subalgebra k K) : K :=
  open Classical in if h : ∃ G : K, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ R) G then h.choose else 1

noncomputable def pointBelow₁ (R : Subalgebra k K) : Subalgebra k K := d.swap.pointBelow₀ R

noncomputable def localEq₁ (R : Subalgebra k K) : K := d.swap.localEq₀ R

theorem swap_blowup₀ : d.swap.blowup₀ = d.blowup₁ := rfl

end JoinDatum

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

instance instPerfectBaseFieldOfCharZero : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k

namespace JoinDatum

theorem isVariety_X : IsNormalVariety d.X := d.xGood.1
theorem isPrincipalizingBlowupModel_W : IsPrincipalizingBlowupModel d.D d.X d.W := d.isFrameA.1
theorem isVariety_W : IsNormalVariety d.W := isVariety_of_isPrincipalizingBlowupModel d.isVariety_X d.isPrincipalizingBlowupModel_W
theorem isCoherentIdeal_β : IsCoherentIdeal d.W d.β := d.isFrameA.2.1

theorem isPrincipalizingBlowupModel_blowup₀ : IsPrincipalizingBlowupModel d.D d.X d.blowup₀ := (bModelIsModelDominatesBoth k K d.D d.X d.W d.β d.xGood d.isFrameA d.J₀ d.isFrameSupportedIdeal_J₀).1.1
theorem isVariety_blowup₀ : IsNormalVariety d.blowup₀ := isVariety_of_isPrincipalizingBlowupModel d.isVariety_X d.isPrincipalizingBlowupModel_blowup₀
theorem modif_blowup₀ : IsProperBirational d.blowup₀ d.W := ((ChartProperties.normalizedBlowupChartDescription k).var d.isVariety_W d.isFrameSupportedIdeal_J₀.1).2.1
theorem over_blowup₀ : LiesOver d.blowup₀ d.W := d.modif_blowup₀.1

theorem isFrameSupportedIdeal_mulIdeal_J₀_J₁ : IsFrameSupportedIdeal d.W d.β (mulIdeal d.J₀ d.J₁) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal d.isVariety_W d.isFrameSupportedIdeal_J₀ d.isFrameSupportedIdeal_J₁
theorem isPrincipalizingBlowupModel_joinBlowup : IsPrincipalizingBlowupModel d.D d.X d.joinBlowup := (bModelIsModelDominatesBoth k K d.D d.X d.W d.β d.xGood d.isFrameA _ d.isFrameSupportedIdeal_mulIdeal_J₀_J₁).1.1
theorem isVariety_joinBlowup : IsNormalVariety d.joinBlowup := isVariety_of_isPrincipalizingBlowupModel d.isVariety_X d.isPrincipalizingBlowupModel_joinBlowup

theorem joinBlowup_eq_nbl_blowup₀ : d.joinBlowup = normalizedBlowup d.blowup₀ (pullback d.W d.J₁) := ((ChartProperties.normalizedBlowupProperties k).mul d.isVariety_W d.isFrameSupportedIdeal_J₀.1 d.isFrameSupportedIdeal_J₁.1).1
theorem swap_joinBlowup : d.swap.joinBlowup = d.joinBlowup := ((ChartProperties.normalizedBlowupProperties k).mul d.isVariety_W d.isFrameSupportedIdeal_J₁.1 d.isFrameSupportedIdeal_J₀.1).2
theorem over_joinBlowup_blowup₀ : LiesOver d.joinBlowup d.blowup₀ := by
  rw [joinBlowup_eq_nbl_blowup₀]
  exact ((ChartProperties.normalizedBlowupChartDescription k).var d.isVariety_blowup₀ ((ChartProperties.idealSheafAxioms k).pull_idl d.isVariety_W (Seeing.isOpenIn_self d.isVariety_blowup₀) d.over_blowup₀ d.isFrameSupportedIdeal_J₁.1).1).2.1.1
theorem over_joinBlowup_blowup₁ : LiesOver d.joinBlowup d.blowup₁ := by
  have := d.swap.over_joinBlowup_blowup₀; rwa [swap_joinBlowup] at this

theorem swap_joinOpen : d.swap.joinOpen = d.joinOpen := by
  ext R
  show R ∈ GlobalStep.joinOpen d.W d.J₁ d.J₀ d.V₁ d.V₀ ↔ R ∈ GlobalStep.joinOpen d.W d.J₀ d.J₁ d.V₀ d.V₁
  unfold GlobalStep.joinOpen
  have h : normalizedBlowup d.W (mulIdeal d.J₁ d.J₀) = normalizedBlowup d.W (mulIdeal d.J₀ d.J₁) := d.swap_joinBlowup
  simp only [Set.mem_ofPred_eq, h]
  tauto

theorem joinOpen_subset : d.joinOpen ⊆ d.joinBlowup := fun R h => h.1

theorem isOpenIn_joinOpen : IsOpenSubspace d.joinOpen d.joinBlowup := by
  have h0 := ((ChartProperties.normalVarietyProperties k).preim d.isVariety_joinBlowup d.isVariety_blowup₀ d.over_joinBlowup_blowup₀ d.isPreGood_V₀.1).1
  have h1 := ((ChartProperties.normalVarietyProperties k).preim d.isVariety_joinBlowup d.swap.isVariety_blowup₀ d.over_joinBlowup_blowup₁ d.isPreGood_V₁.1).1
  have h := (ChartProperties.normalVarietyProperties k).inter h0 h1
  have e : d.joinOpen = {R' ∈ d.joinBlowup | ∃ R ∈ d.V₀, Dominates R' R} ∩ {R' ∈ d.joinBlowup | ∃ R ∈ d.V₁, Dominates R' R} := by
    ext R
    simp only [JoinDatum.joinOpen, GlobalStep.joinOpen, joinBlowup, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [e]; exact h

theorem V₀_subset_blowup₀ : d.V₀ ⊆ d.blowup₀ := d.isPreGood_V₀.1.1

theorem pointBelow₀_spec {R : Subalgebra k K} (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) : d.pointBelow₀ R ∈ d.V₀ ∧ Dominates R (d.pointBelow₀ R) := by
  unfold pointBelow₀; rw [dif_pos h]; exact h.choose_spec

theorem eq_pointBelow₀ {R R₀ : Subalgebra k K} (hR : IsLocalSubalgebra R) (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) (hR₀ : R₀ ∈ d.blowup₀)
    (hd : Dominates R R₀) : R₀ = d.pointBelow₀ R :=
  (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_blowup₀ hR₀ (d.V₀_subset_blowup₀ (d.pointBelow₀_spec h).1) hR hd (d.pointBelow₀_spec h).2

theorem localEq₀_spec {R : Subalgebra k K} (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) :
    IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ R) (d.localEq₀ R) := by
  have hex : ∃ G : K, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ R) G := d.exists_isDeltaLocalEquation_V₀ _ (d.pointBelow₀_spec h).1
  unfold localEq₀; rw [dif_pos hex]; exact hex.choose_spec

theorem localEq₀_ne_zero {R : Subalgebra k K} (h : ∃ R₀ ∈ d.V₀, Dominates R R₀) : d.localEq₀ R ≠ 0 := (d.localEq₀_spec h).1

theorem div_mem_of_isDeltaLocalEquation_blowup₀ {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ d.blowup₀) {G G' : K} (hG : IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R₀ G)
    (hG' : IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R₀ G') : G / G' ∈ R₀ ∧ G' / G ∈ R₀ :=
  isDeltaLocalEquation_ratio_isUnit d.xGood d.isPrincipalizingBlowupModel_blowup₀ d.m_pos hR₀ hG hG'

theorem isDeltaLocalEquation_of_le {D : Derivation k K K} {X W : Model k K} {m : ℕ} {R R' : Subalgebra k K} (hRR' : R ≤ R')
    {G : K} (h : IsDeltaLocalEquation D X W m R G) : IsDeltaLocalEquation D X W m R' G :=
  ⟨h.1, fun E hE hRE => h.2 E hE (le_trans hRR' hRE)⟩

end JoinDatum

theorem le_of_le_of_dominates_center {W : Model k K} (hW : IsNormalVariety W) {R₀ R₀' E : Subalgebra k K} (hR₀ : R₀ ∈ W) (hR₀' : R₀' ∈ W)
    (hE : IsLocalSubalgebra E) (hle : R₀ ≤ E) (hd : Dominates E R₀') : R₀ ≤ R₀' := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨A, hA, hR₀A, hAW⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR₀
  have hAR₀ : A ≤ R₀ := (hb.spec_iff.1 hR₀A).2.1
  obtain ⟨Q, ⟨hQA, hdQ⟩, -⟩ := hb.centre hE (le_trans hAR₀ hle)
  have hQ : Q = R₀' := (ChartProperties.normalVarietyProperties k).dom_eq hW (hAW hQA) hR₀' hE hdQ hd
  subst hQ
  have hAQ : A ≤ Q := (hb.spec_iff.1 hQA).2.1
  obtain ⟨p, -, hp, hR₀eq, -⟩ := hb.atPrime hAR₀ hR₀A
  obtain ⟨q, -, hq, hQeq, -⟩ := hb.atPrime hAQ hQA
  have hqp : ∀ a : A, a ∉ p → a ∉ q := by
    intro a hap haq
    have hu : IsUnitIn R₀ a := by by_contra hn; exact hap ((hp a).2 hn)
    have hnu : ¬ IsUnitIn Q a := (hq a).1 haq
    have hN : (a : K) ∈ nonUnits Q := ⟨hAQ a.2, hnu⟩
    have hN' := hdQ.2 hN
    exact hN'.2 ⟨hN'.1, hu.2.1, hle hu.2.2⟩
  rw [hR₀eq, hQeq]
  unfold localizationAt
  apply Algebra.adjoin_mono
  rintro x (hx | ⟨b, hb', rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, hqp b hb', rfl⟩

namespace JoinDatum

theorem pointBelow₀_mono {R E : Subalgebra k K} (hE : IsLocalSubalgebra E) (hR : ∃ R₀ ∈ d.V₀, Dominates R R₀)
    (hEx : ∃ R₀ ∈ d.V₀, Dominates E R₀) (hRE : R ≤ E) : d.pointBelow₀ R ≤ d.pointBelow₀ E :=
  le_of_le_of_dominates_center d.isVariety_blowup₀ (d.V₀_subset_blowup₀ (d.pointBelow₀_spec hR).1) (d.V₀_subset_blowup₀ (d.pointBelow₀_spec hEx).1) hE
    (le_trans (d.pointBelow₀_spec hR).2.1 hRE) (d.pointBelow₀_spec hEx).2

theorem eq_of_mem_W_of_dominates {S R₀ : Subalgebra k K} (hS : S ∈ d.W) (hSl : IsLocalSubalgebra S) (hR₀ : R₀ ∈ d.blowup₀) (hd : Dominates S R₀) :
    R₀ = S := by
  obtain ⟨RW, hRW, hdW⟩ := d.over_blowup₀ R₀ hR₀
  have h1 : RW = S := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_W hRW hS hSl (Seeing.dominates_trans hd hdW) (Seeing.dominates_refl S)
  subst h1
  exact le_antisymm hd.1 hdW.1

theorem mem_W_of_one_mem_pull_β {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal d.W d.β J) {S : Subalgebra k K} (hS : S ∈ normalizedBlowup d.W J)
    (h1 : (1 : K) ∈ pullback d.W d.β S) : S ∈ d.W ∧ (1 : K) ∈ d.β S :=
  ((bModelIsModelDominatesBoth k K d.D d.X d.W d.β d.xGood d.isFrameA J hJ).1.2 S).2 ⟨hS, h1⟩

theorem isUnitIn_div_of_one_mem_pull_β {R : Subalgebra k K} (hR : R ∈ d.joinOpen) (h1 : (1 : K) ∈ pullback d.W d.β R) {R₀ R₁ : Subalgebra k K}
    (hR₀ : R₀ ∈ d.V₀) (hd₀ : Dominates R R₀) (hR₁ : R₁ ∈ d.V₁) (hd₁ : Dominates R R₁) {G₀ G₁ : K}
    (hG₀ : IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R₀ G₀) (hG₁ : IsDeltaLocalEquation d.D d.X d.blowup₁ d.m R₁ G₁) : IsUnitIn R (G₁ / G₀) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hRW, h1β⟩ := d.mem_W_of_one_mem_pull_β d.isFrameSupportedIdeal_mulIdeal_J₀_J₁ hR.1 h1
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_W hRW
  have e0 : R₀ = R := d.eq_of_mem_W_of_dominates hRW hRl (d.V₀_subset_blowup₀ hR₀) hd₀
  have e1 : R₁ = R := d.swap.eq_of_mem_W_of_dominates hRW hRl (d.swap.V₀_subset_blowup₀ hR₁) hd₁
  rw [e0] at hR₀ hG₀
  rw [e1] at hG₁

  have hG₁' : IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R G₁ := by
    refine ⟨hG₁.1, fun E hE hRE => hG₁.2 E ⟨?_, hE.2⟩ hRE⟩
    have hEW : E ∈ d.W ∧ R ≤ E := ((ChartProperties.normalVarietyProperties k).gen d.isVariety_W hRW).1 (((ChartProperties.normalVarietyProperties k).gen d.isVariety_blowup₀ (d.V₀_subset_blowup₀ hR₀)).2 ⟨hE.1, hRE⟩)
    have h1E : (1 : K) ∈ d.β E := by
      rw [(ChartProperties.idealSheafAxioms k).gen d.isVariety_W d.isCoherentIdeal_β hRW hEW.1 hEW.2]
      have : (1 : K) = (1 : E) • (1 : K) := by simp
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1β)
    have hpE : (1 : K) ∈ pullback d.W d.β E := by
      rw [(ChartProperties.idealSheafAxioms k).pull_self d.isVariety_W d.isCoherentIdeal_β hEW.1]; exact h1E
    exact (((bModelIsModelDominatesBoth k K d.D d.X d.W d.β d.xGood d.isFrameA d.J₁ d.isFrameSupportedIdeal_J₁).1.2 E).1 ⟨hEW.1, h1E⟩).1
  obtain ⟨ha, hb'⟩ := d.div_mem_of_isDeltaLocalEquation_blowup₀ (d.V₀_subset_blowup₀ hR₀) hG₁' hG₀
  exact ⟨ha, div_ne_zero hG₁.1 hG₀.1, by rw [inv_div]; exact hb'⟩

end JoinDatum
end

end Foliation.Curves.GlobalStep
