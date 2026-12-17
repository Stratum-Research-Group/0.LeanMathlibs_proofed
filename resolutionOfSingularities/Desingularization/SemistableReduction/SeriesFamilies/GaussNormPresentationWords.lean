import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isPoint_of_mem (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem isNoetherianRing_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsNoetherianRing R := (hB.pt (isPoint_of_mem hV hW hR)).2.2.2.1

theorem isUnit_iff_of_dominates {R R₀ : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates R R₀) {f : K} (hf : f ∈ R₀) :
    Desingularization.LogRegularModels.IsUnitIn R f ↔ Desingularization.LogRegularModels.IsUnitIn R₀ f := by
  constructor
  · intro h
    by_contra h'
    exact (hd.2 (show f ∈ Desingularization.LogRegularModels.nonUnits R₀ from ⟨hf, h'⟩)).2 h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hd.1 h1, h2, hd.1 h3⟩

theorem hasCenter_of_dominates_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R₀ : Subalgebra k K} (hw : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R₀) :
    w.HasCenter R₀ := by
  refine ⟨le_trans hd.1 hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2, isUnit_iff_of_dominates hd hf]

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨le_trans h₂.1 h₁.1, fun _ hf => h₁.2 (h₂.2 hf)⟩

theorem exists_left_of_forall₂ {α β : Type*} {P : α → β → Prop} : ∀ {as : List α} {bs : List β},
    List.Forall₂ P as bs → ∀ b ∈ bs, ∃ a ∈ as, P a b
  | _, _, List.Forall₂.nil => by simp
  | _, _, List.Forall₂.cons h t => by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hab⟩ := exists_left_of_forall₂ t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem forall₂_trans {α β γ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → γ → Prop}
    (h : ∀ a b c, P a b → Q b c → S a c) : ∀ {as : List α} {bs : List β} {cs : List γ},
    List.Forall₂ P as bs → List.Forall₂ Q bs cs → List.Forall₂ S as cs
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, List.Forall₂.cons h₁ t₁, List.Forall₂.cons h₂ t₂ =>
      List.Forall₂.cons (h _ _ _ h₁ h₂) (forall₂_trans h t₁ t₂)

section
variable {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem isMember_of_isPresentationWordAt {c : PresentationChain F V} {R : Subalgebra k K} {l : List (LocalPresentation k K)} (h : c.IsPresentationWordAt R l) :
    ∀ p ∈ l, IsMember c R p := by
  obtain ⟨l', rfl, h2⟩ := h
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_left_of_forall₂ h2 p hp
    exact Or.inr ⟨m, hm, hpm⟩

theorem isPresentationWordAt_of_presentationsAt_eq {c : PresentationChain F V} {R R' : Subalgebra k K} (hA : ∀ m : PresentationFamily V, m.presentationsAt R = m.presentationsAt R')
    {l : List (LocalPresentation k K)} (h : c.IsPresentationWordAt R l) : c.IsPresentationWordAt R' l := by
  obtain ⟨l', rfl, h2⟩ := h
  exact ⟨l', rfl, h2.imp (fun m p hp => by rw [← hA m]; exact hp)⟩

theorem preservesCoeffs_composeList (hA : CoeffSpanProperties k) {l : List (LocalPresentation k K)} {S : Subalgebra k K} (h : ∀ p ∈ l, PreservesCoeffs p.τ S) :
    PreservesCoeffs (composeList l).τ S := hA.word_keeps l (S := (S : Set K)) S.zero_mem h

theorem preservesCoeffs_composeList_of_isPresentationWordAt (hA : CoeffSpanProperties k) (hC : PresentationChainWordProperties k) {c : PresentationChain F V} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hI : F.G.IsCoveredByInvariantCharts V)
    {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt R l) : PreservesCoeffs (composeList l).τ R :=
  preservesCoeffs_composeList hA fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl p hp)).1
end

theorem gaussNorm_eq_of_coeffSpan_eq (hG : GaussNormProperties k) {σ σ' : Type} {R : Subalgebra k K} {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm R ν)
    {τ : K → MvPowerSeries σ K} {τ' : K → MvPowerSeries σ' K} (hk : PreservesCoeffs τ R) (hk' : PreservesCoeffs τ' R) {f : K}
    (hf : f ∈ R) (hD : coeffSpan R τ {f} = coeffSpan R τ' {f}) : gaussNorm ν (τ f) = gaussNorm ν (τ' f) := by
  have hI : ({f} : Set K) ⊆ R := by simpa using hf
  have h0 : 0 ≤ gaussNorm ν (τ f) := (hG.le_gaussNorm hν (hk f hf)).2.2
  have h0' : 0 ≤ gaussNorm ν (τ' f) := (hG.le_gaussNorm hν (hk' f hf)).2.2
  apply le_antisymm
  · have h1 := (hG.gaussNorm_le_iff_coeffSpan_le τ' hν hk' hI h0').1 (by simp)
    rw [← hD] at h1
    exact (hG.gaussNorm_le_iff_coeffSpan_le τ hν hk hI h0').2 h1 f (Set.mem_singleton f)
  · have h1 := (hG.gaussNorm_le_iff_coeffSpan_le τ hν hk hI h0).1 (by simp)
    rw [hD] at h1
    exact (hG.gaussNorm_le_iff_coeffSpan_le τ' hν hk' hI h0).2 h1 f (Set.mem_singleton f)

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
