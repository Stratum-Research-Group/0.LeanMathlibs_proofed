import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightHomogeneousCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowupOnWall
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem goodOfTorificBlowupOnWall_of_goodOfTorificBlowup (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hMu : ExistsGradingByPowers vk)
    (hWP : PullbackPrincipalOnWall vk) (hWO : WallIsOpenInvariant vk) (hTG : GoodOfTorificBlowup vk) : GoodOfTorificBlowupOnWall vk := by
  intro A B i μ N M a b Ξ hC hM ha hb hΞ R' hR' hgood R'' hR''
  have hR''0 := hR''
  obtain ⟨R₁, hR₁X, -, -, -, A₁, -, hR'A₁, hdom₁⟩ := hR'.1
  have hlocR' : CommutativeAlgebra.IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_spec hB hR'A₁
  obtain ⟨R₀, hR₀, -, -, -, A₂, -, hR''A₂, hdom₂⟩ := hR''
  rw [Set.mem_singleton_iff] at hR₀
  rw [hR₀] at hdom₂
  have hlocR'' : CommutativeAlgebra.IsLocalSubalgebra R'' := isLocalSubalgebra_of_mem_spec hB hR''A₂
  have hR₁m : R₁ ∈ cubeModelSpace i A.F.X A.F.π (fun _ : Unit => μ) (fun _ => N) := hC.X_eq ▸ hR₁X
  obtain ⟨x, hxX, hdomx, hR₁spec⟩ := hR₁m
  have hlocR₁ : CommutativeAlgebra.IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem_spec hB hR₁spec
  obtain ⟨g, hg⟩ := A.pp x hxX
  have hopen : IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt A.F.var hR⟩
  obtain ⟨hπx, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hopen A.F.idl hxX
  have hgπ : g ∈ A.F.π x := by rw [hg]; exact mem_span_singleton_self x g
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf : f ∈ A.F.π x := by rw [hT]; exact Submodule.subset_span hfT
    rw [hg] at hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
    exact hf0 (by rw [← hc, smul_zero])
  have hπB : ∀ S : Subalgebra vk.integer B.K, CommutativeAlgebra.IsLocalSubalgebra S → Dominates S R₁ → B.boundaryIdeal S = span S {i g} := by
    intro S hS hd
    show pullback B.F.X B.F.π S = _
    rw [hI.pull_at B.F.var hR₁X hS hd, hC.π_eq R₁ hR₁X, pullbackIdeal_eq_span_image_of_dominates hV i A.F.var hxX hlocR₁ hdomx, hg,
      span_image_span_singleton i hdomx.1 g, span_span_of_le hd.1]
  have hdx'' : Dominates (R''.comap (i.restrictScalars vk.integer)) x := dominates_comap_of_dominates_map i (dominates_trans hdom₂ (dominates_trans hdom₁ hdomx))
  have hπA : A.boundaryIdeal (R''.comap (i.restrictScalars vk.integer)) = span (R''.comap (i.restrictScalars vk.integer)) {g} := by
    show pullback A.F.X A.F.π _ = _
    rw [hI.pull_at A.F.var hxX (isLocalSubalgebra_comap i hlocR'') hdx'', hg, span_span_of_le hdx''.1]
  have hle₁ := (le_normalization _).trans (le_of_mem_spec hB hR₁spec)
  have hμR₁ : μ ∈ R₁ := hle₁ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))
  have hgN : g ^ N ∈ idealPow A.F.π N x := by
    show g ^ N ∈ ((Submodule.span x (A.F.π x)) ^ N : Submodule x A.K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hgπ) N
  have hyR₁ : i (g ^ N) / μ ∈ R₁ :=
    hle₁ (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨(), ⟨g ^ N, hgN, rfl⟩⟩)))
  have hgR₁ : i g ∈ R₁ := hdomx.1 ((mem_map_iff i x g).2 (hπx hgπ))
  obtain ⟨G, hpc, hComponentHasWeight⟩ := hMu A B i μ N hC
  obtain ⟨E₁, hE₁, hinvB, hR'E₁, -⟩ := (hWO A B i μ N M a b Ξ hC hM ha hb hΞ).2 R' hR'
  have hinv₁ : G.IsHomogeneousSubalgebra E₁ := isHomogeneousSubalgebra_of_forall_component_hasWeight hG hpc hComponentHasWeight hinvB
  obtain ⟨f₁, g₁, -, -, -, -, hu, -, -⟩ := hWP A B i μ N M a b Ξ hC hM ha hb hΞ R' hR'
  have hu' : IsUnitIn R' (μ ^ M * i (g₁ / f₁)) := by rwa [map_div₀, ← mul_div_assoc]
  have htr : Transcendental i.fieldRange μ := hC.indep.transcendental ()
  have hμ0 : μ ≠ 0 := by
    rintro rfl; exact htr isAlgebraic_zero
  have hwu : HasWeight i μ (M : ℤ) (μ ^ M * i (g₁ / f₁)) := ⟨g₁ / f₁, by rw [zpow_natCast, mul_comm]⟩
  have hwg : HasWeight i μ 0 (i g) := ⟨g, by rw [zpow_zero, mul_one]⟩
  have hwμ : HasWeight i μ 1 μ := ⟨1, by rw [map_one, one_mul, zpow_one]⟩
  have hwy : HasWeight i μ (-1) (i (g ^ N) / μ) := ⟨g ^ N, by rw [zpow_neg_one, div_eq_mul_inv]⟩
  have hR₁R' : R₁ ≤ R' := hdom₁.1
  obtain ⟨E, hE, hinvE, hR'E, -, hmem⟩ := exists_isAffineChart_le_forall_mem_list_of_isHomogeneous hB hG G
    [μ ^ M * i (g₁ / f₁), (μ ^ M * i (g₁ / f₁))⁻¹, i g, μ, i (g ^ N) / μ] E₁ hE₁ hinv₁ hR'E₁ (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hu'.1, isHomogeneous_of_hasWeight hpc hwu⟩
      · exact ⟨hu'.2.2, isHomogeneous_of_hasWeight hpc (hasWeight_inv hwu)⟩
      · exact ⟨hR₁R' hgR₁, isHomogeneous_of_hasWeight hpc hwg⟩
      · exact ⟨hR₁R' hμR₁, isHomogeneous_of_hasWeight hpc hwμ⟩
      · exact ⟨hR₁R' hyR₁, isHomogeneous_of_hasWeight hpc hwy⟩)
  have huE := hmem (μ ^ M * i (g₁ / f₁)) (by simp only [List.mem_cons, true_or])
  have huiE := hmem (μ ^ M * i (g₁ / f₁))⁻¹ (by simp only [List.mem_cons, true_or, or_true])
  have hgE := hmem (i g) (by simp only [List.mem_cons, true_or, or_true])
  have hμE := hmem μ (by simp only [List.mem_cons, true_or, or_true])
  have hyE := hmem (i (g ^ N) / μ) (by simp only [List.mem_cons, true_or, or_true])
  have htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have h := hC.gen
    rwa [Set.range_const] at h
  have hrad : i g ∈ radical E {μ} := by
    refine ⟨hgE, N, ?_⟩
    have e : i g ^ N = (⟨i (g ^ N) / μ, hyE⟩ : E) • μ := by
      show i g ^ N = i (g ^ N) / μ * μ
      rw [map_pow, div_mul_cancel₀ _ hμ0]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hTS : InvariantChartSetting i μ E M (g₁ / f₁) g :=
    ⟨htr, htop, hM, hE, isWeightInvariant_of_isHomogeneousSubalgebra hpc hinvE, ⟨huE, hu'.2.1, huiE⟩, hgE, hg0, hμE, hrad⟩
  have hgood' : HasLogCoordinates (principalIdeal (i g)) R' := (hasLogCoordinates_congr (π' := principalIdeal (i g)) (hπB R' hlocR' hdom₁)).1 hgood
  obtain ⟨h1, h2⟩ := hTG i μ E M (g₁ / f₁) g hTS R' hR'E hgood' R'' hR''0
  exact ⟨(hasLogCoordinates_congr (π' := principalIdeal (i g)) (hπB R'' hlocR'' (dominates_trans hdom₂ hdom₁))).2 h1,
    (hasLogCoordinates_congr (π' := principalIdeal g) hπA).2 h2⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
