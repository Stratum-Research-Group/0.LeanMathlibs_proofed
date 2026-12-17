import Desingularization.SemistableReduction.SeriesFamilies.TorificIdealSheaf
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorificIdealOnWall
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TorificIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isIdealSheaf_torificIdeal_on_wall (hB : SubalgebraSpectrumProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hGrad : GradingProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hMu : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsMuPowerGrading k)
    (hGL : MuInvariantChartDescends k) (hWO : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsInvariantOpen k) (hWP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hM : 0 < M) (ha : A.IsStable a) (hb : A.IsStable b) (hΞ : B.IsStable Ξ) :
    Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (torificIdeal i μ M) := by
  apply hCoherentIdealProperties.loc
  intro R' hR'
  obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.exists_dominates_mu_mem_of_mem_wall hB hCF hc hR'
  obtain ⟨E, hE, hEinv, hRE, hEW⟩ := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).2 R' hR'
  obtain ⟨G, hGpc, hGhom⟩ := hMu A B i μ N hc
  have hGE : G.IsInvariant E := isInvariant_of_hasMuWeight hGrad B.F.G G hGpc hGhom hEinv
  obtain ⟨f, g, hf0, hg0, -, -, hu, -, -⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  obtain ⟨u, hu_def⟩ : ∃ u, u = μ ^ M * i (g / f) := ⟨_, rfl⟩
  have huR : Desingularization.LogRegularModels.IsUnitIn R' u := by rw [hu_def, map_div₀, ← mul_div_assoc]; exact hu
  have huG : u ∈ G.pc (fun _ => (M : ℤ)) := by
    rw [← SetLike.mem_coe, hGpc]
    exact ⟨g / f, by rw [hu_def, zpow_natCast, mul_comm]⟩
  have huG' : u⁻¹ ∈ G.pc (-(fun _ => (M : ℤ))) := G.inv _ _ huG
  have hBuinv : G.IsInvariant (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ {u, u⁻¹})) :=
    hGrad.adjoin (gradingInv_bot G) (by
      rintro x (rfl | rfl)
      · exact ⟨_, huG⟩
      · exact ⟨_, huG'⟩)
  have hBufg : (Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ {u, u⁻¹})).FG := by
    classical
    refine ⟨{u, u⁻¹}, le_antisymm ?_ ?_⟩
    · apply Algebra.adjoin_mono
      intro x hx
      right
      simpa using hx
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro x hx
        exact (bot_le : (⊥ : Subalgebra k B.K) ≤ _) hx
      · intro x hx
        apply Algebra.subset_adjoin
        simpa using hx
  have hBuR : Algebra.adjoin k (((⊥ : Subalgebra k B.K) : Set B.K) ∪ {u, u⁻¹}) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k B.K) ≤ R') hx)
      (by rintro x (rfl | rfl); exacts [huR.1, huR.2.2]))
  obtain ⟨h, hhE, hhG, hhR, hBuh⟩ := hGrad.spread hGE hBuinv hBufg hRE hBuR
  have hh0 : h ≠ 0 := hhR.2.1
  obtain ⟨hE'ch, hE'spec⟩ := hB.away_chart hE hhE hh0
  have hRE' : R' ∈ Desingularization.LogRegularModels.spec (away E h) := by rw [hE'spec]; exact ⟨hRE, hhR⟩
  have hGE' : G.IsInvariant (away E h) := hGrad.adjoin hGE (by
    rintro x rfl
    obtain ⟨l, hl⟩ := hhG
    exact ⟨-l, G.inv _ _ hl⟩)
  have hInvMu : IsMuInvariant i μ (away E h) := isMuInvariant_of_gradingInv G hGpc hGE'
  have huE' : Desingularization.LogRegularModels.IsUnitIn (away E h) (μ ^ M * i (g / f)) := by
    rw [← hu_def]
    exact ⟨hBuh (Algebra.subset_adjoin (Or.inr (Or.inl rfl))), huR.2.1,
      hBuh (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))⟩
  have htr : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen
    rwa [Set.range_const] at this
  obtain ⟨-, hSl, -, -⟩ := hGL A.K B.K i μ (away E h) M (g / f) htr hgen hM hE'ch hInvMu huE'
  choose S hSfin hSsub hSwt hSspan using hSl
  have hwt : ∀ R ∈ Desingularization.LogRegularModels.spec (away E h), ∀ l : Fin M, Desingularization.SemistableReduction.Cubes.weightIdeal i μ l.1 R = Desingularization.LogRegularModels.spanIn R (S (l.1 : ℤ)) :=
    fun R hR l => by rw [weightIdeal_eq_spanIn_hasMuWeight]; exact hSspan _ R hR
  have hne : ∀ l : Fin M, ∃ s ∈ S (l.1 : ℤ), s ≠ 0 := by
    intro l
    by_contra hcon
    push Not at hcon
    have hmem : μ ^ l.1 ∈ Desingularization.SemistableReduction.Cubes.weightIdeal i μ l.1 R' :=
      Submodule.subset_span ⟨R'.pow_mem hμR _, 1, by rw [map_one, one_mul]⟩
    rw [hwt R' hRE' l] at hmem
    have hbot : Submodule.span R' (S (l.1 : ℤ)) = ⊥ := Submodule.span_eq_bot.mpr hcon
    have h2 : μ ^ l.1 ∈ Submodule.span R' (S (l.1 : ℤ)) := hmem
    rw [hbot] at h2
    exact pow_ne_zero _ hμ0 ((Submodule.mem_bot _).mp h2)
  choose t ht ht0 using hne
  let Sp : Set B.K := {x | ∃ t : Fin M → B.K, (∀ l, t l ∈ S (l.1 : ℤ)) ∧ x = ∏ l, t l}
  have hGen : IsGeneratedOn (away E h) (torificIdeal i μ M) Sp := by
    refine ⟨?_, fun R hR => torificIdeal_eq_spanIn_prods (fun l : Fin M => S (l.1 : ℤ)) (hwt R hR)⟩
    rintro _ ⟨t', ht', rfl⟩
    exact Subalgebra.prod_mem _ fun l _ => hSsub _ (ht' l)
  have hmem : ∏ l, t l ∈ Sp := ⟨t, ht, rfl⟩
  have hnz : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => ht0 l
  exact ⟨away E h, Sp, hE'ch, hRE', hGen, _, hmem, hnz⟩
end Desingularization.SemistableReduction.BallFamilies.TorificIdeal
