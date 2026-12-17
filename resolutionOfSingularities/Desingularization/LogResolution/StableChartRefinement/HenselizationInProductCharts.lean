import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartDescentOfNormSurjectivity
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.PushedBall.LocalHenselization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isInUnitBall_iff {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} :
    IsInUnitBall (normValuation Ω) S x π ↔ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall S x π := by
  refine and_congr ⟨fun ⟨θ, h1, h2⟩ => ⟨θ, h1, h2⟩, fun ⟨θ, h1, h2⟩ => ⟨θ.toNNReal, ?_, fun f => ?_⟩⟩ Iff.rfl
  · exact Real.toNNReal_lt_one.2 h1
  · exact (Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans (h2 f))).2 (h2 f)

theorem IsInUnitBall.normValuation_sub_lt_one {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsInUnitBall (normValuation Ω) S x π) (f : S) :
    normValuation Ω (π f - f) < 1 := let ⟨_, h1, h2⟩ := h.1; (h2 f).trans_lt h1

theorem mem_henselizationOver {κ : Subfield Ω} {w : Valuation Ω ℝ≥0} {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) :
    f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ w F := Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hf

variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem pointsExtendToToricRefinement [CompleteSpace Ω] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) :
    PointsExtendToToricRefinement k Ω := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro K C C' h hT π hπ
  obtain ⟨π', h1, h2, h3⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.pointsLiftAlongToricRefinement_of_uniformlyClose p (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk) LocalUniformizationCharts.uniformlyClose_of_groundClose K C C' h hT π hπ
  exact ⟨π', h1, h2, fun hb => isInUnitBall_iff.2 (h3 (isInUnitBall_iff.1 hb))⟩

theorem existsProductChart [CompleteSpace Ω] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) :
    ExistsProductChart k Ω := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro K C N a hG
  exact LocalUniformizationCharts.existsChartAdjoinGaussUnits p hk K C N a hG.1 fun P d => by simpa using hG.2 P d

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem chartHenselizationClosed_of_chartIsIntegrallyClosed (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (_hN : ChartIsIntegrallyClosed k Ω (normValuation Ω)) :
    ChartHenselizationClosed k Ω (normValuation Ω) := by
  obtain ⟨p, _, _, -⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K C hG
  obtain ⟨⟨S, h1, h2, h3, h4⟩, h5, h6⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.henselizationClosureProperties p κ K C hG
  exact ⟨⟨S, h1, h2, fun f hf => by exact_mod_cast h3 f hf, fun f hf h => h4 f hf (congrArg NNReal.toReal h)⟩, h5, h6⟩

theorem pointsExtendToHenselization (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : PointsExtendToHenselization k Ω := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K C hG hF S h hS
  obtain ⟨h1, h2, h3⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.henselizationPointExtension_of_charP p hk κ K C hG hF S h hS
  refine ⟨h1, h2, fun z => ?_⟩
  obtain ⟨hκ, F, z₀, e1, e2, e3⟩ := h3 z
  letI := Desingularization.LogResolution.ThickLocalUniformization.algebraOfLE hκ
  exact ⟨F, z₀, e1, (IsPresentedFunction.groundIn_iff_overField (isFFiniteSubfield_of_isCenterOfFiniteType hG) hκ fun _ => rfl).2 e2, e3⟩

theorem henselianFunctionValuesMemHenselization (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : HenselianFunctionValuesMemHenselization k Ω := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K C hG A _ gA I F a₀ π hF hπ hI hl
  by_cases hg : IsGround gA
  · obtain ⟨ι, hι, ρ, hρ, hc⟩ := hl hg
    letI : Field gA := hg.1.toField
    let e : gA ≃+* κ := RingEquiv.ofBijective ι ⟨ι.injective, hι⟩
    letI : Algebra κ A := (gA.subtype.comp e.symm.toRingHom).toAlgebra
    refine Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.presentedFunctionMemHenselization p κ K C hG A I F a₀ π
      (IsPresentedFunction.overField_of_ground_le_range κ (fun x hx => ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩) hF) hπ hI ⟨ρ, hρ, fun c => ?_⟩
    have := hc (e.symm c)
    rwa [show ι (e.symm c) = c from e.apply_symm_apply c] at this
  · obtain ⟨⟨S, hS, hle, -, -⟩, -, -⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.henselizationClosureProperties p κ K C hG
    have hm : ∀ z, z ∈ localHenselization κ (normValuation Ω) C.R → z ∈ S.toSubring := fun z hz => by
      show z ∈ (S : Set Ω); rw [hS]; exact hz
    have hm' : ∀ z : S.toSubring, (z : Ω) ∈ localHenselization κ (normValuation Ω) C.R := fun z => by
      show (z : Ω) ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ C.R; rw [← hS]; exact z.2
    have hκ : κ.toSubring ≤ S.toSubring := fun c hc => hle (mem_centerRing_of_isCenterOfFiniteType hG c hc)
    letI := Desingularization.LogResolution.ThickLocalUniformization.algebraOfLE hκ
    let φ : A →+* S.toSubring := π.codRestrict _ fun z => hm _ (hπ z)
    have hF' : IsPresentedFunctionWithResidue (groundIn κ S.toSubring) (I.map φ) (fun χ => F (χ.comp φ)) (φ a₀) :=
      IsPresentedFunction.comp_ringHom φ (fun x hx => Ideal.mem_map_of_mem φ hx) (fun h => (hg h).elim) hF
    have hle1 : ∀ z : S.toSubring, ‖(z : Ω)‖ ≤ 1 := fun z => by
      obtain ⟨⟨S', hS', -, h3, -⟩, -, -⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.henselizationClosureProperties p κ K C hG
      exact h3 _ (by show (z : Ω) ∈ (S' : Set Ω); rw [hS']; exact hm' z)
    have hsm : ∀ z ∈ I.map φ, ‖S.toSubring.subtype z‖ < 1 := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hI y hy
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      | smul c x _ hx => rw [smul_eq_mul, map_mul, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hle1 c) (norm_nonneg _) hx
    obtain ⟨h1, h2⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.presentedFunctionMemHenselization p κ K C hG S.toSubring (I.map φ) _ (φ a₀) S.toSubring.subtype
      ((IsPresentedFunction.groundIn_iff_overField (isFFiniteSubfield_of_isCenterOfFiniteType hG) hκ fun _ => rfl).1 hF') hm' hsm ⟨0, one_pos, fun c => by
        show ‖(c : Ω) - c‖ ≤ 0; simp⟩
    refine ⟨h1, fun μ hμ hd => h2 μ hμ fun z hz => ?_⟩
    have : S.toSubring.subtype z / μ ∈ S := by
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hm _ (hd y hy)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
      | smul c x _ hx => rw [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem c.2 hx
    exact hm' ⟨_, this⟩

theorem stabilityProperties (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : StabilityProperties k Ω := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K C hG N a g hGa hg hga hl
  obtain ⟨h1, h2, h3⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.stabilityCriteria_of_chartGroundedOfDenOverOrLE p hk (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk) κ K C hG N a g hGa hg hga hl
  exact ⟨h1, h2, fun M c g' hN hGc h => h3 M c g' hN hGc fun f hf =>
    ⟨(h f hf).1, (h f hf).2.1, henselizationOver_subset_closure _ _ (h f hf).2.2.1, henselizationOver_subset_closure _ _ (h f hf).2.2.2⟩⟩

variable (k Ω) in
theorem henselizationInProductCharts : HenselizationInProductCharts k Ω := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K hV
  exact Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.henselizationEventuallyInChart p hk (LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)) κ K hV.2

theorem chartDescendsAlongEmbedding : ChartDescendsAlongEmbedding k Ω (normValuation Ω) := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K A₁ A₂ C₂ ϑ C' hl hF hF' hr hG hA₁ hA₂ hR h1 h2 h3 h4 h5
  have hκ : ∀ c : κ, (c : Ω) ∈ K := fun c => hA₁.le_toSubalgebra (hA₁.ground_subset c c.2)
  obtain ⟨C₀, e1, e2, e3, e4, hr', e5⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.existsChartDescent_of_monomialProperties p hk (LocalUniformizationCharts.monomialProperties_of_charP p hk) κ K A₁ A₂ C₂ ϑ hκ (movedGround κ ϑ) C'
    (fun z => ⟨by rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩, by rintro ⟨c, rfl⟩; exact ⟨⟨c, hκ c⟩, c.2, rfl⟩⟩)
    (hl.imp fun ρ hρ => ⟨hρ.1, fun c => hρ.2 ⟨c, hκ c⟩ c.2⟩) hF hF' hr hA₁ hA₂ hR hG h1 h2
    (fun f hf h => h3 f hf (by exact_mod_cast h)) h4
    (fun i => by
      obtain ⟨a, h6, h7⟩ := h5 i
      exact ⟨a, h6, show ((normValuation Ω _ : ℝ≥0) : ℝ) = 1 by rw [h7]; rfl⟩)
  exact ⟨C₀, e1, e2, e3, e4, hr', fun i => ⟨(e5 i).1, NNReal.eq (e5 i).2⟩⟩

def LocalHenselization.PointsExtendToHenselization (k Ω : Type u) [Field k] [NormedField Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg → IsFull w K →
    ∀ (S : Subalgebra k Ω) (h : C.R ≤ S), (S : Set Ω) = localHenselization κg w C.R →
    ∀ π : C.R →ₐ[k] Ω, (∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : C.R, w (π f - f) ≤ θ) →
    ∃ π' : S →ₐ[k] Ω, (∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : S, w (π' f - f) ≤ θ) ∧ π'.comp (Subalgebra.inclusion h) = π

omit [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem pointsExtendToHenselization_of_chartHenselizationClosed (hL : ChartHenselizationClosed k Ω (normValuation Ω)) (hP : PointsExtendToHenselization k Ω) : Desingularization.LogResolution.PushedBall.LocalHenselization.PointsExtendToHenselization k Ω (normValuation Ω) := by
  rintro κ K C hG hF S h hS π ⟨θ, hθ, hπ⟩
  have hπn : ∀ f : C.R, ‖π f - f‖ < 1 := fun f => by exact_mod_cast (hπ f).trans_lt hθ
  have nr : ∀ x y : Ω, ‖y‖ ≤ max ‖y - x‖ ‖x‖ := fun x y => by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have hpt : IsCentredPoint C.R ![] π := ⟨fun f => ⟨(nr f _).trans (max_le (hπn f).le (by exact_mod_cast C.valuation_le_one f.2)),
    fun hf => (nr f _).trans_lt (max_lt (hπn f) hf)⟩, fun i => Fin.elim0 i⟩
  obtain ⟨π', ⟨hπ'pt, hcomp⟩, -⟩ := (hP κ K C hG hF S h hS).1 π hpt
  obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL C hG C.centerSubalgebra_centerRing.symm
  have hS1 : ∀ f : S, ‖(f : Ω)‖ ≤ 1 := fun f => by
    have : (f : Ω) ∈ H.S := by rw [H.mem_subalgebra_iff, ← hS]; exact f.2
    exact_mod_cast H.le_one _ this
  have hid : IsCentredPoint S ![] S.val := ⟨fun f => ⟨hS1 f, id⟩, fun i => Fin.elim0 i⟩
  have hall := ((hP κ K C hG hF S h hS).2.1 S.val hid π' hπ'pt).2 θ fun f => by
    have : π' ⟨f, h f.2⟩ = π f := by rw [← hcomp]; rfl
    rw [this]; exact hπ f
  exact ⟨π', ⟨θ, hθ, hall⟩, hcomp⟩

namespace HenselizationDescent
omit [IsUltrametricDist Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem exists_subalgebra_eq_localHenselization {w : Valuation Ω ℝ≥0} {κg : Subfield Ω} (hL : ChartHenselizationClosed k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K)
    (hG : C.IsCenterOfFiniteType κg) :
    ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg w C.R ∧ C.R ≤ S ∧ ∀ B : Subalgebra k Ω, B ≤ S → centerSubalgebra w B ≤ S := by
  obtain ⟨⟨S, hS, hRS, -, hinv⟩, -⟩ := hL κg K C hG
  refine ⟨S, hS, hRS, fun B hB => ?_⟩
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hB hg) (hinv _ (hB hh) h1)
end HenselizationDescent

namespace HahnFieldRefinements
theorem chartHenselizationClosed (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ChartHenselizationClosed k Ω (normValuation Ω) :=
  chartHenselizationClosed_of_chartIsIntegrallyClosed hw (LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)

theorem chartDescendsAlongEmbedding (_hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ChartDescendsAlongEmbedding k Ω (normValuation Ω) := Desingularization.LogResolution.PushedBall.chartDescendsAlongEmbedding

theorem existsStableRefinementOfCorankZero_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : ExistsStableRefinementOfCorankZero k Ω (normValuation Ω) := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K C hG hx N a n g hc hGa h
  exact (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.existsChartDescent_and_properties_of_isNormSurjective p hk hB.exists_norm_eq).2.2.2.2.2.2.2.1 κ K C hG hx N a n g hc hGa fun t =>
    ⟨fun z => congrArg NNReal.toReal ((h t).1 z), (h t).2⟩

theorem pointsExtendToHenselization (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hPointsExtend : PointsExtendToHenselization k Ω) : Desingularization.LogResolution.PushedBall.LocalHenselization.PointsExtendToHenselization k Ω (normValuation Ω) :=
  pointsExtendToHenselization_of_chartHenselizationClosed (chartHenselizationClosed hw) hPointsExtend

theorem existsStableRefinementOfFull_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : ExistsStableRefinementOfFull k Ω (normValuation Ω) := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro κ K C hG hF A N a S n g hGa hD hS h1 h2
  exact (Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.existsChartDescent_and_properties_of_isNormSurjective p hk hB.exists_norm_eq).2.2.2.2.2.2.1 κ K C hG hF A N a S n g hGa hD hS
    (fun t => ⟨fun z => congrArg NNReal.toReal ((h1 t).1 z), (h1 t).2⟩)
    fun t h hh => ⟨(h2 t h hh).1, fun π hπ m hm μ hμ e1 e2 m' μ' e3 e4 =>
      let r := (h2 t h hh).2 π (isInUnitBall_iff.2 hπ) m hm μ hμ e1 e2 m' μ' e3 e4
      ⟨congrArg NNReal.toReal r.1, by exact_mod_cast r.2⟩⟩
end HahnFieldRefinements

end Desingularization.LogResolution.PushedBall
