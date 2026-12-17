import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma isCoherentIdealSheaf_wall_torificIdeal (hB : SpecLocalizationProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hGrad : GradedSubalgebraProperties vk) (hCF : CubeProperties vk) (hMu : ExistsGradingByPowers vk)
    (hGL : InvariantChartComapIsChart vk) (hWO : WallIsOpenInvariant vk) (hWP : PullbackPrincipalOnWall vk)
    {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hΞ : B.IsStableIdeal Ξ) :
    IsCoherentIdealSheaf (wall A B i μ M a b Ξ) (torificIdeal i μ M) := by
  apply hIdealSheafProperties.loc
  intro R' hR'
  obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
  obtain ⟨E, hE, hEinv, hRE, hEW⟩ := (hWO A B i μ N M a b Ξ hc hM ha hb hΞ).2 R' hR'
  obtain ⟨G, hGpc, hGhom⟩ := hMu A B i μ N hc
  have hGE : G.IsHomogeneousSubalgebra E := isHomogeneousSubalgebra_of_homogeneous_hasWeight hGrad B.F.G G hGpc hGhom hEinv
  obtain ⟨f, g, hf0, hg0, -, -, hu, -, -⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  obtain ⟨u, hu_def⟩ : ∃ u, u = μ ^ M * i (g / f) := ⟨_, rfl⟩
  have huR : IsUnitIn R' u := by rw [hu_def, map_div₀, ← mul_div_assoc]; exact hu
  have huG : u ∈ G.pc (fun _ => (M : ℤ)) := by
    rw [← SetLike.mem_coe, hGpc]
    exact ⟨g / f, by rw [hu_def, zpow_natCast, mul_comm]⟩
  have huG' : u⁻¹ ∈ G.pc (-(fun _ => (M : ℤ))) := G.inv _ _ huG
  have hBuinv : G.IsHomogeneousSubalgebra (Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ {u, u⁻¹})) :=
    hGrad.adjoin (isHomogeneousSubalgebra_bot G) (by
      rintro x (rfl | rfl)
      · exact ⟨_, huG⟩
      · exact ⟨_, huG'⟩)
  have hBufg : (Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ {u, u⁻¹})).FG := by
    classical
    refine ⟨{u, u⁻¹}, le_antisymm ?_ ?_⟩
    · apply Algebra.adjoin_mono
      intro x hx
      right
      simpa using hx
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro x hx
        exact (bot_le : (⊥ : Subalgebra vk.integer B.K) ≤ _) hx
      · intro x hx
        apply Algebra.subset_adjoin
        simpa using hx
  have hBuR : Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer B.K) : Set B.K) ∪ {u, u⁻¹}) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra vk.integer B.K) ≤ R') hx)
      (by rintro x (rfl | rfl); exacts [huR.1, huR.2.2]))
  obtain ⟨h, hhE, hhG, hhR, hBuh⟩ := hGrad.spread hGE hBuinv hBufg hRE hBuR
  have hh0 : h ≠ 0 := hhR.2.1
  obtain ⟨hE'ch, hE'spec⟩ := hB.away_chart hE hhE hh0
  have hRE' : R' ∈ spec (away E h) := by rw [hE'spec]; exact ⟨hRE, hhR⟩
  have hGE' : G.IsHomogeneousSubalgebra (away E h) := hGrad.adjoin hGE (by
    rintro x rfl
    obtain ⟨l, hl⟩ := hhG
    exact ⟨-l, G.inv _ _ hl⟩)
  have hInvMu : IsWeightInvariant i μ (away E h) := isWeightInvariant_of_isHomogeneousSubalgebra G hGpc hGE'
  have huE' : IsUnitIn (away E h) (μ ^ M * i (g / f)) := by
    rw [← hu_def]
    exact ⟨hBuh (Algebra.subset_adjoin (Or.inr (Or.inl rfl))), huR.2.1,
      hBuh (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))⟩
  have htr : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen
    rwa [Set.range_const] at this
  obtain ⟨-, hSl, -, -⟩ := hGL A.K B.K i μ (away E h) M (g / f) htr hgen hM hE'ch hInvMu huE'
  choose S hSfin hSsub hSwt hSspan using hSl
  have hwt : ∀ R ∈ spec (away E h), ∀ l : Fin M, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l.1 R = span R (S (l.1 : ℤ)) :=
    fun R hR l => by rw [weightIdeal_eq_span_hasWeight]; exact hSspan _ R hR
  have hne : ∀ l : Fin M, ∃ s ∈ S (l.1 : ℤ), s ≠ 0 := by
    intro l
    by_contra hcon
    push Not at hcon
    have hmem : μ ^ l.1 ∈ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l.1 R' :=
      Submodule.subset_span ⟨R'.pow_mem hμR _, 1, by rw [map_one, one_mul]⟩
    rw [hwt R' hRE' l] at hmem
    have hbot : Submodule.span R' (S (l.1 : ℤ)) = ⊥ := Submodule.span_eq_bot.mpr hcon
    have h2 : μ ^ l.1 ∈ Submodule.span R' (S (l.1 : ℤ)) := hmem
    rw [hbot] at h2
    exact pow_ne_zero _ hμ0 ((Submodule.mem_bot _).mp h2)
  choose t ht ht0 using hne
  let Sp : Set B.K := {x | ∃ t : Fin M → B.K, (∀ l, t l ∈ S (l.1 : ℤ)) ∧ x = ∏ l, t l}
  have hGen : IsGeneratedOn (away E h) (torificIdeal i μ M) Sp := by
    refine ⟨?_, fun R hR => torificIdeal_eq_span_prod (fun l : Fin M => S (l.1 : ℤ)) (hwt R hR)⟩
    rintro _ ⟨t', ht', rfl⟩
    exact Subalgebra.prod_mem _ fun l _ => hSsub _ (ht' l)
  have hmem : ∏ l, t l ∈ Sp := ⟨t, ht, rfl⟩
  have hnz : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => ht0 l
  have hSpfin : Sp.Finite := by
    refine ((Set.Finite.pi (t := fun l : Fin M => S (l.1 : ℤ)) fun l => hSfin _).image
      (fun t : Fin M → B.K => ∏ l, t l)).subset ?_
    rintro _ ⟨t', ht', rfl⟩
    exact ⟨t', fun l _ => ht' l, rfl⟩
  exact ⟨away E h, Sp, hE'ch, hRE', hSpfin, hGen, _, hmem, hnz⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
