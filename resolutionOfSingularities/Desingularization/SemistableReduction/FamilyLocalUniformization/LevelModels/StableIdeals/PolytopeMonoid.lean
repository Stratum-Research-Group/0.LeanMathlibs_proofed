import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LogChartFiberCover
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SimplexPolynomialAlgebra
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelChartAtVerticalPoint
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {S A' : Subalgebra kk L.formField} {ρ c d : ℕ}
    {x : Fin ρ → L.formFieldˣ} {Q₀ : AddSubmonoid (Fin ρ → ℤ)} {y : Fin c → L.formField} {W : Fin d → L.formField} {a : Fin ρ → ℕ}

theorem simplexChartAlgebra_exists_eq_div (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) (z : K) :
    ∃ u ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁, ∃ w ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁, w ≠ 0 ∧ z = u / w := by
  set A'' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ with hA''
  have hin : ∀ w ∈ A', L.incl w ∈ A'' := fun w hw => Algebra.subset_adjoin (Or.inl ⟨w, hw, rfl⟩)
  have h1 : ∀ f : L.formField, ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ L.incl f = u / w := by
    intro f
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := h.chart.2.1 f
    exact ⟨_, hin p hp, _, hin q hq, (map_ne_zero L.incl).2 hq0, map_div₀ _ _ _⟩
  have h2 : ∀ t : g.Eb, ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ algebraMap g.Eb K t = u / w := by
    intro t
    rcases le_or_gt (g.vE t) 1 with ht | ht
    · exact ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_ground_mem_of_valuation_le_one A'' ht, 1, A''.one_mem, one_ne_zero, (div_one _).symm⟩
    · have ht0 : t ≠ 0 := fun h0 => by rw [h0, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      refine ⟨1, A''.one_mem, algebraMap g.Eb K t⁻¹, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_ground_mem_of_valuation_le_one A'' ?_, (map_ne_zero _).2 (inv_ne_zero ht0), ?_⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ ht.le
      · rw [map_inv₀, one_div, inv_inv]
  obtain ⟨n, cc, f, rfl⟩ := L.gen z
  refine Finset.sum_induction _ (fun z => ∃ u ∈ A'', ∃ w ∈ A'', w ≠ 0 ∧ z = u / w) ?_ ?_ ?_
  · rintro _ _ ⟨u, hu, w, hw, hw0, rfl⟩ ⟨u', hu', w', hw', hw0', rfl⟩
    exact ⟨u * w' + w * u', A''.add_mem (A''.mul_mem hu hw') (A''.mul_mem hw hu'), w * w', A''.mul_mem hw hw',
      mul_ne_zero hw0 hw0', div_add_div _ _ hw0 hw0'⟩
  · exact ⟨0, A''.zero_mem, 1, A''.one_mem, one_ne_zero, (zero_div _).symm⟩
  · intro i _
    obtain ⟨u, hu, w, hw, hw0, e1⟩ := h2 (cc i)
    obtain ⟨u', hu', w', hw', hw0', e2⟩ := h1 (f i)
    exact ⟨u * u', A''.mul_mem hu hu', w * w', A''.mul_mem hw hw', mul_ne_zero hw0 hw0', by rw [e1, e2, div_mul_div_comm]⟩

theorem simplexChartAlgebra_fg (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁).FG := by
  obtain ⟨G, hG1, hG2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.exists_finset_monomialTerm_generating hM1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOMonoid_simplexMonoid L.toDiscretelyValuedSubfield a i₁)
  obtain ⟨s, hs⟩ := h.chart.1
  refine Subalgebra.fg_def.2 ⟨L.incl '' (s : Set L.formField) ∪ (G : Set K), ((Finset.finite_toSet s).image _).union (Finset.finite_toSet G),
    le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · rintro z (⟨w, hw, rfl⟩ | hz)
    · exact Algebra.subset_adjoin (Or.inl ⟨w, hs ▸ Algebra.subset_adjoin hw, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := hG1 z hz
      exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  · rintro z (⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩)
    · have hle : A' ≤ L.comapSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.formField) ∪ (G : Set K))) := by
        rw [← hs]
        exact Algebra.adjoin_le fun t ht => Algebra.subset_adjoin (Or.inl ⟨t, ht, rfl⟩)
      exact hle hw
    · exact hG2 _ (fun t ht => Algebra.subset_adjoin (Or.inr ht)) q hq

theorem exists_mem_spec_dominates_of_le {AX R : Subalgebra g.vE.integer K} [IsLocalRing R] (hle : AX ≤ R) :
    ∃ R0 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec AX, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R0 := by
  let p : Ideal AX := (IsLocalRing.maximalIdeal R).comap (Subalgebra.inclusion hle)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ b : AX, b ∉ p ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (b : K) := by
    intro b
    have : b ∈ p ↔ ¬ IsUnit (Subalgebra.inclusion hle b) := by
      show Subalgebra.inclusion hle b ∈ IsLocalRing.maximalIdeal R ↔ _
      rw [IsLocalRing.mem_maximalIdeal]; rfl
    rw [this, not_not, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
    exact ⟨fun hh => ⟨hle b.2, hh.1, hh.2⟩, fun hh => ⟨hh.2.1, hh.2.2⟩⟩
  set T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt AX p with hT
  have hTR : T ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hle hz
    · exact ((hmem b).1 hb).2.2
  refine ⟨T, ⟨p, hp, rfl⟩, hTR, fun f hf => ⟨hTR hf.1, fun hu => hf.2 ⟨hf.1, hu.2.1, ?_⟩⟩⟩
  obtain ⟨a', b', hb', hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hp hf.1
  have hb'U := (hmem b').1 hb'
  have ha'U : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (a' : K) := by
    rw [← hab]
    exact ⟨R.mul_mem hu.1 hb'U.1, mul_ne_zero hu.2.1 hb'U.2.1, by rw [mul_inv]; exact R.mul_mem hu.2.2 hb'U.2.2⟩
  have : f⁻¹ = (b' : K) * (a' : K)⁻¹ := by
    rw [← hab, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb'U.2.1, one_mul]
  rw [this]
  exact T.mul_mem (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ b'.2) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal ((hmem a').2 ha'U))
end

theorem radical_boundaryIdeal_eq_radical_monomialTerm {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {AX R : Subalgebra g.vE.integer A.K}
    (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec AX ⊆ A.variety) [IsLocalRing R] (hle : AX ≤ R) {r : ℕ} (e : Fin r → A.Kˣ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (A.boundaryIdeal R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (A.F.ϖ, 0)} := by
  have ht : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (A.F.ϖ, 0) = algebraMap g.Eb A.K A.F.ϖ := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.term_eq_algebraMap_mul_monomial, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.laurentMonomial_zero, mul_one]
  rw [ht]
  obtain ⟨R0, hR0, hd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mem_spec_dominates_of_le hle
  have key : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (A.boundaryIdeal R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb A.K A.F.ϖ} := by
    show ((Submodule.span R ((Submodule.span R {f | ∃ R0 ∈ A.F.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R0 ∧ f ∈ A.F.π R0} : Submodule R A.K) : Set A.K) :
      Submodule R A.K) : Set A.K) = ((Submodule.span R {algebraMap g.Eb A.K A.F.ϖ} : Submodule R A.K) : Set A.K)
    rw [Submodule.span_eq]
    congr 1
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro f ⟨R1, hR1, hd1, hf⟩
      rw [A.F.const R1 hR1] at hf
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hf
      exact Submodule.mem_span_singleton.2 ⟨⟨t, hd1.1 t.2⟩, rfl⟩
    · rintro f rfl
      refine Submodule.subset_span ⟨R0, hAX hR0, hd, ?_⟩
      rw [A.F.const R0 (hAX hR0)]
      exact Submodule.subset_span rfl
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical
  rw [key]

theorem simplexChartAlgebraIsLogChart_of_polytopeMonoidFG {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SimplexChartAlgebraIsLogChart g := by
  intro A L S A' ρ c d x Q₀ y W a i₁ h ha
  have hfr := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra_exists_eq_div h i₁
  obtain ⟨hEt, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isEtaleInclusion_simplexChartAlgebra_and_integrallyClosed hM1 h i₁ ha hfr
  have hlt : g.vE A.F.ϖ < 1 := by
    have h1 : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) < 1 := by rw [A.F.nrm]; exact Real.exp_lt_one_iff.2 (by norm_num)
    exact_mod_cast h1
  have hne : A.F.ϖ ≠ 0 := by
    intro h0
    have h1 := A.F.nrm
    rw [h0, map_zero] at h1
    exact absurd h1.symm (Real.exp_pos _).ne'
  refine ⟨⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra_fg hM1 h i₁, hfr, hN⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOMonoid_simplexMonoid _ _ _, ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra_le_simplexChartAlgebra h i₁, hEt⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logMonomialsLinearIndependent_complementCoordinates h i₁ ha _,
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.const_mem_polytopeMonoid hlt.le, hne, fun q _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_uniformizer_pow_div_mem_oMonoid _ hlt q, ?_⟩
  rintro R ⟨p, hp, rfl⟩
  obtain ⟨AX, -, hAXX, hAXle⟩ := h.ovX
  have hloc : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) p) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp
  have hle : AX ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) p :=
    hAXle.trans (le_trans (Algebra.adjoin_mono Set.subset_union_left) fun z hz => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ hz)
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.radical_boundaryIdeal_eq_radical_monomialTerm A hAXX hle _

theorem existsLogChartOfMultOne_of_polytopeMonoidFinitelyGenerated {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLogChartOfMultOne_of_levelChartExists g (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelChartExistsAtVerticalPoint g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebraIsLogChart_of_polytopeMonoidFG g hM1) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logChartCoversFiber g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebraEqLiftOfExponentsEqOne g)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
