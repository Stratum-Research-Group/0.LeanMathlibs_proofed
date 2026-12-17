import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.PrincipalBlowupGoodUnitLocus
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.LevelLocalizedChainSameTorus
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

theorem isSemistableAt_of_isUnitIn {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {ϖ : K} {S : Subalgebra kk K}
    (hG : Nonempty (Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {ϖ}))) (hu : Desingularization.LogRegularModels.IsUnitIn S ϖ) : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ S := by
  obtain ⟨C⟩ := hG
  obtain ⟨a₀, ha₀, hbd, hrad⟩ := C.bdry
  have hnon : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits S := fun a ha h0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
  have hneg : ∀ a : Fin C.r → ℤ,
      ((∏ i, C.e i ^ (-a) i : Kˣ) : K) = ((∏ i, C.e i ^ a i : Kˣ) : K)⁻¹ := by
    intro a
    rw [← Units.val_inv_eq_inv_val, ← Finset.prod_inv_distrib]
    simp only [Pi.neg_apply, zpow_neg]
  have hQ0 : ∀ a ∈ C.Q, -a ∈ C.Q → a = 0 := by
    intro a ha hna
    by_contra h0
    have h1 := hnon a ha h0
    have h2 := hnon (-a) hna (neg_ne_zero.2 h0)
    rw [hneg] at h2
    exact h1.2 ⟨h1.1, Units.ne_zero _, h2.1⟩
  have ha0 : a₀ = 0 := by
    by_contra h
    have h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.spanIn S {ϖ}) := by
      refine ⟨S.one_mem, 1, Submodule.subset_span ?_⟩
      rw [one_pow]
      exact Submodule.mem_span_singleton.2
        ⟨⟨ϖ⁻¹, hu.2.2⟩, by rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hu.2.1⟩
    rw [hrad] at h1
    obtain ⟨-, n, hn⟩ := h1
    rw [one_pow] at hn
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
    rw [Subalgebra.smul_def] at hr
    have h2 := hnon a₀ ha₀ h
    exact h2.2 ⟨h2.1, Units.ne_zero _, by rw [← eq_inv_of_mul_eq_one_left hr]; exact r.2⟩
  have hQ : ∀ a ∈ C.Q, a = 0 := fun a ha => by
    obtain ⟨n, hn⟩ := hbd a ha
    rw [ha0, smul_zero, zero_sub] at hn
    exact hQ0 a ha hn
  have hr : IsEmpty (Fin C.r) := by
    by_contra hne
    obtain ⟨i⟩ := not_isEmpty_iff.1 hne
    have h1 : (Pi.single i 1 : Fin C.r → ℤ) ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := by
      rw [C.gen]; trivial
    have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le _).2 fun a ha => by rw [hQ a ha]; exact AddSubgroup.zero_mem _
    have h2 := congrFun (AddSubgroup.mem_bot.1 (hle h1)) i
    simp at h2
  refine ⟨C, fun a => ⟨fun _ i => (hr.false i).elim, fun _ => ?_⟩, ?_⟩
  · rw [Subsingleton.elim a 0]; exact C.Q.zero_mem
  · rw [Finset.univ_eq_empty, Finset.prod_empty, inv_one, mul_one]; exact hu

theorem closeUp_eq_of_mem (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] {K : Type u} [Field K] [Algebra kk K]
    {V : Desingularization.LogRegularModels.Model kk K} {J : Desingularization.LogRegularModels.IdealSheaf kk K}
    {R : Subalgebra kk K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) (hR : R ∈ V) : Desingularization.LogRegularModels.extendByClosure V J R = J R := by
  have hat := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) hV) hJ hR
  ext f
  constructor
  · rintro ⟨-, h⟩
    exact h R hR le_rfl
  · intro hf
    refine ⟨hat.1 hf, fun R' hR' hle => ?_⟩
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).gen hV hJ hR hR' hle]
    exact Submodule.subset_span hf

theorem existsCloseUpBlowupWithGoodUnitLocus_of_isAlgClosed_of_charP (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCloseUpBlowupWithGoodUnitLocus g := by
  intro hNL hlt hm A L B₀ φ₁ 𝔨 hin sG 𝔍 φ₀ hsG h𝔍 hφ₀ hφ₀G
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdealSheafAxioms := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B₀.F.X := B₀.F.var
  have hπe : B₀.F.π = L.uniformizerIdeal := B₀.hπ
  have htopX : (⊤ : Subalgebra kk L.formField) ∈ B₀.F.X := by
    obtain ⟨⟨s, -, ⟨A', hA'⟩, hch, hU⟩, -⟩ := hXv
    rw [hU]
    exact Set.mem_biUnion hA' (hB.top (hch A' hA').2.1)
  have htop : (⊤ : Subalgebra kk L.formField) ∈ sG.𝒳 :=
    hsG.full ⊤ htopX ⟨trivial, L.formUniformizer_ne_zero_of_form, trivial⟩
  have hGv : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) := by
    obtain ⟨s, hfin, hch, hU⟩ := hin.ref.lev.1
    refine ⟨⟨s, hfin, ?_, fun A' h => (hch A' h).1, hU⟩,
      fun R hR R' hR' O hO h1 h2 => A.F.var.2 R hR.1 R' hR'.1 O hO h1 h2⟩
    by_contra hne
    obtain ⟨R, hR, -⟩ := sG.loc ⊤ htop (fun _ _ => trivial)
    rw [hU, Set.not_nonempty_iff_eq_empty.1 hne] at hR
    simp at hR
  obtain ⟨s', hs'⟩ := hNL kk g A.K L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) sG 𝔨 𝔍 hGv hin.ref.idl h𝔍.idl h𝔍.dn hin.ref.lev.2.2
  have hI₀ := hm B₀.toTowerFrame sG.𝒳 𝔍 hsG.op hsG.inv ⟨⊤, htop⟩ h𝔍.idl
    (by rw [hπe]; exact h𝔍.cos) (by rw [hπe]; exact h𝔍.mono)
  obtain ⟨F', c', pp, hπ, fx, hX, hIL, htor⟩ := hlt B₀.toTowerFrame (Desingularization.LogRegularModels.extendByClosure sG.𝒳 𝔍) hI₀.1
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup sG.𝒳 𝔍) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var sG.var h𝔍.idl).1
  have key : ∀ S ∈ F'.X, (1 : L.formField) ∈ Desingularization.LogRegularModels.pullback B₀.F.X φ₀ S →
      ∃ S₀ ∈ sG.𝒳, Desingularization.LogRegularModels.Dominates S S₀ ∧ S ∈ Desingularization.LogRegularModels.normalizedBlowup sG.𝒳 𝔍 := by
    intro S hS h1
    have hSl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB F'.var hS
    rw [hX] at hS
    obtain ⟨S₀, hS₀, j, hj, hj0, A', hA', hSA, hd⟩ := hS
    rw [hIdealSheafAxioms.pull_at (J := φ₀) hXv hS₀ hSl hd] at h1
    have hat := hIdealSheafAxioms.at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hXv) hφ₀.1.1 hS₀
    have hS₀V : S₀ ∈ sG.𝒳 :=
      (hφ₀G S₀ hS₀).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_of_one_mem_spanIn_of_dominates hB hSl hd hat.1 hat.2.1 h1)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.closeUp_eq_of_mem kk sG.var h𝔍.idl hS₀V] at hj hA'
    exact ⟨S₀, hS₀V, hd, S₀, hS₀V, j, hj, hj0, A', hA', hSA, hd⟩
  have hdn : ∀ S ∈ F'.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S → (1 : L.formField) ∈ Desingularization.LogRegularModels.pullback B₀.F.X φ₀ S →
      ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S = L.comapSubalgebra R := by
    intro S hS hv h1
    obtain ⟨-, -, -, hSN⟩ := key S hS h1
    exact s'.vert S (hs' ▸ hSN) hv
  refine ⟨Desingularization.LogRegularModels.extendByClosure sG.𝒳 𝔍, F', c', pp, hπ, fx, hX, hIL, htor,
    (((Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.localizedFrameCompatibility kk p 0 hE) B₀.toTowerFrame _ F' c' hIL).2.2.2.2.1 φ₀ hφ₀.1).2.1 hφ₀,
    ⟨?_, hdn⟩, ?_⟩
  · intro S _ R₀ hR₀ hd
    have h0 := sG.sub R₀ hR₀
    exact Submodule.subset_span ⟨L.comapSubalgebra R₀, hsG.op.1 h0, hd, (hφ₀G _ (hsG.op.1 h0)).2 h0⟩
  · intro S hS h1
    by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
    · obtain ⟨R, hR, hvR, rfl⟩ := hdn S hS hv h1
      exact (hin.ref.ss R hR hvR).2
    · obtain ⟨S₀, hS₀V, hd, hSN⟩ := key S hS h1
      have hSl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB F'.var hS
      have hp₀ : L.formUniformizer ∈ S₀ := sG.pin S₀ hS₀V
      have hu : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer := by
        by_contra hn
        exact hv ⟨hd.1 hp₀, hn⟩
      have hu₀ : Desingularization.LogRegularModels.IsUnitIn S₀ L.formUniformizer := by
        by_contra hn
        exact (hd.2 ⟨hp₀, hn⟩).2 hu
      have hS₀N := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_normalizedBlowup_of_one_mem kk sG.var h𝔍.idl hS₀V (h𝔍.dn.2 S₀ hS₀V hu₀)
      have he : S = S₀ := hVar.dom_eq hNv hSN hS₀N hSl ⟨le_rfl, subset_rfl⟩ hd
      rw [he]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isSemistableAt_of_isUnitIn (hsG.hor S₀ hS₀V hu₀) hu₀

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
