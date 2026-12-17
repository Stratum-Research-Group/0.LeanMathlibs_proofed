import Desingularization.SemistableReduction.LocalDominatingModels.RoundTransportsToOverlap
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.DominationMonotonicity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes.RoundTransportsToOverlap
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundTransportsToOverlap_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (_C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap k := by
  intro A B i T N s₀ V₀ C₀ c₀ J₀ c₀' s₁ V₁ C₁ c₁ J₁ c₁' hb₀ ha₀ hb₁ ha₁ ht₀ ht₁ σ hσ
  have var0 : Desingularization.LogRegularModels.IsNormalVariety C₀.X := C₀.var
  have var1 : Desingularization.LogRegularModels.IsNormalVariety C₁.X := C₁.var
  have hVV : Desingularization.LogRegularModels.IsOpenSubspace (V₀ ∩ V₁) (Desingularization.LogRegularModels.normalizedBlowup A.space s₀) := L.var.inter hb₀.op hb₁.op
  set O : Desingularization.LogRegularModels.Model k B.K := {z | z ∈ C₁.X ∧ z ∈ C₀.X ∧ ∃ y ∈ V₀ ∩ V₁, Desingularization.LogRegularModels.Dominates z (y.map i)} with hO
  have hO₁ : Desingularization.LogRegularModels.IsOpenSubspace O C₁.X := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isOpenSubspace_setOf_mem_inter_dominates_map L i var1 hb₀.loc.op hVV
  have hO₀ : Desingularization.LogRegularModels.IsOpenSubspace O C₀.X := by
    have h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isOpenSubspace_setOf_mem_inter_dominates_map L i var0 hb₁.loc.op hVV
    have e : O = {z | z ∈ C₀.X ∧ z ∈ C₁.X ∧ ∃ y ∈ V₀ ∩ V₁, Desingularization.LogRegularModels.Dominates z (y.map i)} := by
      ext z; simp only [hO, Set.mem_ofPred_eq]; tauto
    rw [e]; exact h
  have htop : Desingularization.LogRegularModels.Dominates (⊤ : Subalgebra k B.K) ((⊤ : Subalgebra k A.K).map i) := by
    apply BallPresentationCoeffsIndependent.dominates_map_of_dominates_comap
    refine ⟨fun x _ => Algebra.mem_top, ?_⟩
    rintro f ⟨-, hf⟩
    exact ⟨Algebra.mem_top, fun hu => hf ⟨Algebra.mem_top, hu.2.1, Algebra.mem_top⟩⟩
  have hne : O.Nonempty := ⟨⊤, L.var.top var1, L.var.top var0, ⊤, ⟨ht₀, ht₁⟩, htop⟩
  have varO : Desingularization.LogRegularModels.IsNormalVariety O := L.var.openVar B.K O C₁.X var1 hO₁ hne
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c₀' C₀.X σ := ⟨hσ.1.1, hσ.1.2.1, hσ.2⟩
  have hEqv := (FC.chainProperties.eqv_of_inv_blowup c₀' var0 C₀.inv hInv).1
  have hJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c₀' C₀.X (BirationalAlgebra.integralClosureIdeal σ) := (FC.stability.icl_rad c₀' var0 C₀.inv hEqv hInv).1
  obtain ⟨m₀, hM₀, hm₀⟩ := ha₀
  obtain ⟨m₁, hM₁, hm₁⟩ := ha₁
  have htor : c₁'.tor = c₀'.tor :=
    FC.tor.congr (hb₁.loc.G_eq ▸ c₁'.isTor) (hb₀.loc.G_eq ▸ c₀'.isTor)
  have hT : ∀ z ∈ C₀.X, T ∈ z := by
    intro z hz
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hb₀.loc.op.1 hz
    exact hd.1 ((Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hb₀.cube).2.2.2.2.2.1 () |>.2 R hR).1
  have hSO : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c₁' O (BirationalAlgebra.integralClosureIdeal σ) := by
    refine ⟨isCoherentIdeal_mono hJ.1 (fun z hz => hz.2.1), ?_⟩
    intro R hR p hp
    have hR0 : R ∈ C₀.X := hR.2.1
    have hR1 : R ∈ C₁.X := hR.1
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · rw [htor]; exact hJ.2 R hR0 _ (Or.inl rfl)
    · rw [hM₁] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨mB, hmB, hBm⟩ := exists_mem_left_of_forall₂ hb₁.loc.lifts hm
        obtain ⟨m', hm', hBm'⟩ := exists_mem_right_of_forall₂ hb₀.loc.lifts hmB
        have hp' : p ∈ m'.presentationsAt R := by rw [hBm' R hR0, ← hBm R hR1]; exact hpm
        exact hJ.2 R hR0 p (Or.inr ⟨m', by rw [hM₀]; exact List.mem_append_left _ hm', hp'⟩)
      · rw [List.mem_singleton] at hm
        subst hm
        obtain ⟨p₀, hp₀⟩ := FC.chainProperties.at_ne m₀ var0 hR0
        have hk₀ := hJ.2 R hR0 p₀ (Or.inr ⟨m₀, by rw [hM₀]; simp, hp₀⟩)
        have hsp : ((Submodule.span R (BirationalAlgebra.integralClosureIdeal σ R) : Submodule R B.K) : Set B.K) = BirationalAlgebra.integralClosureIdeal σ R :=
          L.icl.span.1
        have hbs := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ballCoeffsIndependentOfNeighborhood_of_familyResults L FC A B i T N s₀ s₁ V₀ V₁ R p₀ p hb₀.cube hb₀.st.1 hb₁.st.1 hb₀.op.1
          hb₁.op.1 (hT R hR0) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.isLocalSubalgebra_of_mem_of_isNormalVariety L var0 hR0) hR.2.2 (hm₀ R hR0 p₀ hp₀) (hm₁ R hR1 p hpm)
          (Submodule.span R (BirationalAlgebra.integralClosureIdeal σ R))
        intro f hf
        have h := hbs (fun g hg => by
          have hg' : g ∈ BirationalAlgebra.integralClosureIdeal σ R := by rw [← hsp]; exact hg
          rw [hsp]; exact hk₀ g hg') f (Submodule.subset_span hf)
        rwa [hsp] at h
  have hτS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c₁' C₁.X (Desingularization.LogRegularModels.extendByClosure O (BirationalAlgebra.integralClosureIdeal σ)) := FC.stability.close c₁' var1 C₁.inv varO hSO
  obtain ⟨⟨hτI, hτG, hτst⟩, -⟩ := (FC.stability.sinv c₁' var1 C₁.inv).1 hτS
  have hcg := L.closeGen var1 varO hSO.1
  have hπI : Desingularization.LogRegularModels.IsCoherentIdeal C₁.X (Desingularization.LogRegularModels.pullback C₁.X C₁.π) := ((L.model.var (L.model.self C₁).1).2.2.2.1).1
  have hpull : ∀ R ∈ O, Desingularization.LogRegularModels.pullback C₁.X (Desingularization.LogRegularModels.pullback C₁.X C₁.π) R = Desingularization.LogRegularModels.pullback C₀.X C₀.π R := by
    intro R hR
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.pullback_apply_of_mem L var1 hR.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.pullback_apply_of_mem L var1 hR.1, spanIn_spanIn, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap.pullback_apply_of_mem L var0 hR.2.1,
      hb₁.loc.π_eq R hR.1, hb₀.loc.π_eq R hR.2.1]
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn O (BirationalAlgebra.integralClosureIdeal σ) (Desingularization.LogRegularModels.pullback C₁.X (Desingularization.LogRegularModels.pullback C₁.X C₁.π)) := by
    intro R hR
    rw [hpull R hR]
    refine (hσ.1.2.2 R hR.2.1).trans (radical_mono ?_)
    intro f hf
    exact Submodule.subset_span (L.icl.span.2.2.1 (Submodule.subset_span hf))
  have hτ : c₁'.IsStable C₁.X (Desingularization.LogRegularModels.extendByClosure O (BirationalAlgebra.integralClosureIdeal σ)) := ⟨⟨hτI, hτG, hcg.2.2.1 _ hπI hcos⟩, hτst⟩
  refine ⟨Desingularization.LogRegularModels.extendByClosure O (BirationalAlgebra.integralClosureIdeal σ), hτ, ?_⟩
  rintro z ⟨hz0, hz1⟩ ⟨y, hy, hdy⟩ u hu R
  have hzO : z ∈ O := ⟨hz1, hz0, y, hy, hdy⟩
  have hcz : u.HasCenter z := by
    obtain ⟨-, -, R', hR', hc⟩ := hu
    rw [Set.mem_singleton_iff] at hR'
    rwa [hR'] at hc
  have hn1 := (L.normalizedBlowupChartDescription.res var1 hτI hO₁).1
  have hn0 := (L.normalizedBlowupChartDescription.res var0 hσ.1.1 hO₀).1
  have hicl : Desingularization.LogRegularModels.normalizedBlowup O σ = Desingularization.LogRegularModels.normalizedBlowup O (Desingularization.LogRegularModels.extendByClosure O (BirationalAlgebra.integralClosureIdeal σ)) :=
    L.nbl2.icl varO (isCoherentIdeal_mono hσ.1.1 fun z hz => hz.2.1) (isCoherentIdeal_mono hτI fun z hz => hz.1) (fun R hR => by
      rw [hcg.2.1 R hR]
      exact (L.icl.span.2.2.2).symm)
  constructor
  · rintro ⟨hR, hc⟩
    have hd : Desingularization.LogRegularModels.Dominates R z := by
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
      have e : R₁ = z := L.valuation_point.cen_uniq var1 hR₁ hz1 (hasCenter_of_dominates hc hd) hcz
      rwa [e] at hd
    have hR' : R ∈ Desingularization.LogRegularModels.normalizedBlowup O (Desingularization.LogRegularModels.extendByClosure O (BirationalAlgebra.integralClosureIdeal σ)) := by rw [hn1]; exact ⟨hR, z, hzO, hd⟩
    rw [← hicl, hn0] at hR'
    exact ⟨hR'.1, hc⟩
  · rintro ⟨hR, hc⟩
    have hd : Desingularization.LogRegularModels.Dominates R z := by
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR
      have e : R₁ = z := L.valuation_point.cen_uniq var0 hR₁ hz0 (hasCenter_of_dominates hc hd) hcz
      rwa [e] at hd
    have hR' : R ∈ Desingularization.LogRegularModels.normalizedBlowup O σ := by rw [hn0]; exact ⟨hR, z, hzO, hd⟩
    rw [hicl, hn1] at hR'
    exact ⟨hR'.1, hc⟩

end Desingularization.SemistableReduction.Cubes
