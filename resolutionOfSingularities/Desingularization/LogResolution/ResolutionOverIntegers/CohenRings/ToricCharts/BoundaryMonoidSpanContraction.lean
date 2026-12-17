import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ReducedExpansionContraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ContractionSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialSpanContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem mem_spanIn_boundaryMonoid_of_mem_spanIn_normalizedBlowup (hW : FrobeniusLiftBase Λ p κ red sb t ph) (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ)
    (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hM : ToricChartMonomialProperties Λ) (hL : ReducedExpansionContraction Λ)
    {X V : PointSpace Λ K} {π₀ J : IdealSheaf Λ K} (hpu : ¬ IsUnit (p : Λ))
    (hpX : ∀ R ∈ X, (p : K) ∈ π₀ R) (htX : ∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R)
    (hG : IsGoodOverBase X π₀ V) (hJ : IsCoherentIdeal V J) (hJm : ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R)
    {R R' : Subalgebra Λ K} (hR : R ∈ V) (hPS : IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R)
    (hR' : R' ∈ normalizedBlowup V J) (hRR' : R ≤ R') {M : Set K}
    (hM' : M ⊆ boundaryMonoid (pullback X π₀) R') {g : K} (hgR : g ∈ R) (hgM : g ∈ spanIn R' M) :
    g ∈ spanIn R ({g | g ∈ R ∧ g ∈ spanIn R' M} ∩ boundaryMonoid (pullback X π₀) R) := by
  have hup : pullback X π₀ R' = spanIn R' (pullback X π₀ R) := pullback_eq_spanIn_pullback_of_mem_normalizedBlowup hB hVar hI hN hG hJ hR hR' hRR'
  obtain ⟨hX, hπ, hV, hOv, hgood⟩ := hG
  have hπR : pullback X π₀ R ⊆ R := MinimalExponents.pullback_subset hX hπ R
  obtain ⟨R₀, hR₀, hd₀⟩ := hOv R hR
  have hpR : (p : K) ∈ pullback X π₀ R := natCast_mem_pullback hpX hR₀ hd₀
  have htR : ∀ i, algebraMap Λ K (t i) ∈ pullback X π₀ R := fun i => Submodule.subset_span ⟨R₀, hR₀, hd₀, htX R₀ hR₀ i⟩
  obtain ⟨C⟩ := hgood R hR
  by_cases hg0 : g = 0
  · rw [hg0]; exact Submodule.zero_mem _
  by_cases h1 : (1 : K) ∈ radicalIn R (pullback X π₀ R)
  · have h1R : (1 : K) ∈ spanIn R (pullback X π₀ R) := by obtain ⟨-, n, hn⟩ := h1; rwa [one_pow] at hn
    have h1R' : (1 : K) ∈ pullback X π₀ R' := by rw [hup]; exact spanIn_mono_subalgebra hRR' h1R
    rcases M.eq_empty_or_nonempty with hM0 | ⟨m, hmM⟩
    · exfalso; rw [hM0] at hgM; unfold spanIn at hgM; simp at hgM; exact hg0 hgM
    have hmU : IsUnitIn R' m := by
      obtain ⟨hmR, -, hmrad⟩ := hM' hmM
      obtain ⟨-, n, hn⟩ := hmrad h1R'
      rw [one_pow] at hn
      exact LogRegularLocus.isUnitIn_of_one_mem_spanIn_singleton hmR hn
    have h1M : (1 : K) ∈ spanIn R' M := by
      have : (1 : K) = m⁻¹ * m := (inv_mul_cancel₀ hmU.2.1).symm
      rw [this]; exact mul_mem_spanIn hmU.2.2 (Submodule.subset_span hmM)
    have h1Mono : (1 : K) ∈ boundaryMonoid (pullback X π₀) R :=
      ⟨R.one_mem, one_ne_zero, fun x hx => ⟨hπR hx, 1, by rw [pow_one]; exact mem_spanIn_one_of_mem (hπR hx)⟩⟩
    rw [show g = g * 1 from (mul_one g).symm]
    exact mul_mem_spanIn hgR (Submodule.subset_span ⟨⟨R.one_mem, h1M⟩, h1Mono⟩)
  have hRpt : IsChartPoint R := MinimalExponents.isChartPoint_of_isNormalVariety hV hR
  obtain ⟨-, -, -, hRnoeth, -⟩ := hB.pt hRpt
  have hJR : J R ⊆ R := (hI.at_pt ⟨subset_rfl, fun _ h => hVar.pt hV h⟩ hJ hR).1
  obtain ⟨T₀, hT₀S, hT₀f, hT₀span⟩ :=
    hB.fin_span (A := R) (S := J R ∩ boundaryMonoid (pullback X π₀) R) hRnoeth (fun x hx => hJR hx.1)
  have hJgen : J R = spanIn R T₀ := (hJm R hR).trans hT₀span.symm
  have hmono_e : ∀ m ∈ T₀, ∃ a ∈ C.Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial C.e a := fun m hm =>
    C.mono m (hT₀S hm).2.1 (hT₀S hm).2.2.1 (hT₀S hm).2.2.2
  choose! aa haa uu huu hmu using hmono_e
  set Γ : Set (Fin C.r → ℤ) := aa '' T₀ with hΓdef
  have hΓf : Γ.Finite := hT₀f.image _
  have hΓQ : Γ ⊆ C.Q := by rintro _ ⟨m, hm, rfl⟩; exact haa m hm
  set S : Set K := unitMonomial C.e '' Γ with hSdef
  have hSf : S.Finite := hΓf.image _
  have hJS : J R = spanIn R S := by
    rw [hJgen]; apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset; intro m hm
      rw [hmu m hm]
      exact mul_mem_spanIn (huu m hm).1 (Submodule.subset_span ⟨aa m, ⟨m, hm, rfl⟩, rfl⟩)
    · apply spanIn_subset_spanIn_of_subset; rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      have : unitMonomial C.e (aa m) = (uu m)⁻¹ * m := by
        rw [eq_inv_mul_iff_mul_eq₀ (huu m hm).2.1]; exact (hmu m hm).symm
      rw [this]; exact mul_mem_spanIn (huu m hm).2.2 (Submodule.subset_span hm)
  obtain ⟨A, hA, hRA, hAV⟩ := hVar.pt hV hR
  obtain ⟨f₁, hf₁A, hf₁U, hf₁⟩ := hB.spread hRA hSf (by
    rintro x ⟨a, ha, rfl⟩
    exact C.mem a (hΓQ ha))
  have hA₁ := hB.away_chart hA hf₁A hf₁U.2.1
  have hRA₁ : R ∈ spec (away A f₁) := by rw [hA₁.2]; exact ⟨hRA, hf₁U⟩
  have hA₁V : spec (away A f₁) ⊆ V := fun x hx => hAV (by rw [hA₁.2] at hx; exact hx.1)
  have hSA₁ : S ⊆ away A f₁ := fun x hx => hf₁ hx
  obtain ⟨SJ, hSJf, -, -, hSJ⟩ := hJ (away A f₁) hA₁.1 hA₁V
  obtain ⟨u₁, hu₁A, hu₁U, hu₁⟩ : ∃ u ∈ away A f₁, IsUnitIn R u ∧ ∀ x ∈ hSJf.toFinset,
      x ∈ spanIn (away (away A f₁) u) S := by
    apply exists_isUnitIn_forall_away_of_finset (P := fun x B => x ∈ spanIn B S)
    · intro x B B' hBB' hx; exact spanIn_mono_subalgebra hBB' hx
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      have : x ∈ spanIn R S := by rw [← hJS, hSJ R hRA₁]; exact Submodule.subset_span hx
      exact exists_isUnitIn_mem_spanIn_away hB hRA₁ this
  have hA₂ := hB.away_chart hA₁.1 hu₁A hu₁U.2.1
  have hRA₂ : R ∈ spec (away (away A f₁) u₁) := by rw [hA₂.2]; exact ⟨hRA₁, hu₁U⟩
  obtain ⟨u₂, hu₂A, hu₂U, hu₂⟩ : ∃ u ∈ away (away A f₁) u₁, IsUnitIn R u ∧ ∀ y ∈ hSf.toFinset,
      y ∈ spanIn (away (away (away A f₁) u₁) u) SJ := by
    apply exists_isUnitIn_forall_away_of_finset (P := fun y B => y ∈ spanIn B SJ)
    · intro y B B' hBB' hy; exact spanIn_mono_subalgebra hBB' hy
    · intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      have : y ∈ spanIn R SJ := by rw [← hSJ R hRA₁, hJS]; exact Submodule.subset_span hy
      exact exists_isUnitIn_mem_spanIn_away hB hRA₂ this
  set A₃ := away (away (away A f₁) u₁) u₂ with hA₃def
  have hA₃ := hB.away_chart hA₂.1 hu₂A hu₂U.2.1
  have hRA₃ : R ∈ spec A₃ := by rw [hA₃.2]; exact ⟨hRA₂, hu₂U⟩
  have hA₃A₁ : spec A₃ ⊆ spec (away A f₁) := fun x hx => by
    rw [hA₃.2] at hx; have := hx.1; rw [hA₂.2] at this; exact this.1
  have hA₃V : spec A₃ ⊆ V := fun x hx => hA₁V (hA₃A₁ hx)
  have hA₁A₃ : away A f₁ ≤ A₃ := (le_away _ u₁).trans (le_away _ u₂)
  have hgen3 : IsGeneratedOn A₃ J S := by
    refine ⟨fun x hx => hA₁A₃ (hSA₁ hx), fun R₁ hR₁ => ?_⟩
    rw [hSJ R₁ (hA₃A₁ hR₁)]
    have hA₃R₁ : A₃ ≤ R₁ := le_of_mem_spec hR₁
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset; intro x hx
      exact spanIn_mono_subalgebra ((le_away _ u₂).trans hA₃R₁) (hu₁ x (hSJf.mem_toFinset.2 hx))
    · apply spanIn_subset_spanIn_of_subset; intro y hy
      exact spanIn_mono_subalgebra hA₃R₁ (hu₂ y (hSf.mem_toFinset.2 hy))
  obtain ⟨g₁, hg₁A, hπg, hgrad⟩ := ToricChartStructure.exists_generator_of_isPrincipalAt_or_isSncAt hW hA₃.1 hRA₃ hπR hPS
  obtain ⟨s₀, hs₀A, hs₀U, hs₀⟩ : ToricChartStructure.HasPrincipalOpenNeighborhood A₃ R (fun R₁ => (p : K) ∈ spanIn R₁ {g₁} ∧
      ∀ i, algebraMap Λ K (t i) ∈ spanIn R₁ {g₁}) :=
    ToricChartStructure.HasPrincipalOpenNeighborhood.and hB (ToricChartStructure.HasPrincipalOpenNeighborhood.mem_spanIn hB hRA₃ (hπg hpR))
      (ToricChartStructure.HasPrincipalOpenNeighborhood.forall_of_fintype hB _ fun i => ToricChartStructure.HasPrincipalOpenNeighborhood.mem_spanIn hB hRA₃ (hπg (htR i)))
  have hA₃' := hB.away_chart hA₃.1 hs₀A hs₀U.2.1
  have hRA₃' : R ∈ spec (away A₃ s₀) := by rw [hA₃'.2]; exact ⟨hRA₃, hs₀U⟩
  have hg₁A' : g₁ ∈ away A₃ s₀ := le_away _ _ hg₁A
  let π' : IdealSheaf Λ K := fun R₁ => spanIn R₁ {g₁}
  have hrr : radicalIn R (pullback X π₀ R) = radicalIn R (π' R) := by
    show _ = radicalIn R (spanIn R {g₁})
    rw [SncPrincipalization.radicalIn_spanIn]
    apply Set.Subset.antisymm
    · exact (SncPrincipalization.radicalIn_mono hπg).trans (SncPrincipalization.radicalIn_spanIn R {g₁}).subset
    · exact (SncPrincipalization.radicalIn_mono (Set.singleton_subset_iff.2 hgrad)).trans (SncPrincipalization.radicalIn_idem R _).subset
  have h1' : (1 : K) ∉ π' R := by
    intro h1g
    apply h1
    rw [hrr]; exact ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1g⟩
  let C' : LogCoordinates R (π' R) := SncPrincipalization.logCoordOfRadicalEq hπR hrr C
  obtain ⟨s₄, hs₄A, hs₄U, α, ⟨T, -⟩, hπT⟩ : ∃ s ∈ away A₃ s₀, IsUnitIn R s ∧ ∃ α : Fin C.r → ℤ,
      (∃ _T : SubalgebraToricChart p (away (away A₃ s₀) s) C.Q C.e α, True) ∧
      ∀ R'' ∈ spec (away (away A₃ s₀) s), π' R'' = spanIn R'' {unitMonomial C.e α} := by
    obtain ⟨s, hs, hsU, α, ⟨T, -⟩, hr⟩ := hE p κ red ee m sb t ph hW K π' (away A₃ s₀) R {g₁} hpu hA₃'.1 hRA₃'
      (Set.finite_singleton g₁) ⟨Set.singleton_subset_iff.2 hg₁A', fun R₁ _ => rfl⟩
      (fun R₁ hR₁ => by rw [hA₃'.2] at hR₁; exact (hs₀ R₁ hR₁.1 hR₁.2).1)
      (fun R₁ hR₁ i => by rw [hA₃'.2] at hR₁; exact (hs₀ R₁ hR₁.1 hR₁.2).2 i)
      h1' ⟨g₁, rfl⟩ C'
    exact ⟨s, hs, hsU, α, ⟨T, trivial⟩, hr⟩
  set A₄ := away (away A₃ s₀) s₄ with hA₄def
  have hA₄ := hB.away_chart hA₃'.1 hs₄A hs₄U.2.1
  have hRA₄ : R ∈ spec A₄ := by rw [hA₄.2]; exact ⟨hRA₃', hs₄U⟩
  have hA₄V : spec A₄ ⊆ V := fun x hx => hA₃V (by
    rw [hA₄.2] at hx; have := hx.1; rw [hA₃'.2] at this; exact this.1)
  have hgen4 : IsGeneratedOn A₄ J S := LogRegularLocus.isGeneratedOn_away hB hA₃'.1 hs₄A hs₄U.2.1
    (LogRegularLocus.isGeneratedOn_away hB hA₃.1 hs₀A hs₀U.2.1 hgen3)
  have hradα : radicalIn R (pullback X π₀ R) = radicalIn R {unitMonomial C.e α} := by
    rw [hrr, hπT R hRA₄, SncPrincipalization.radicalIn_spanIn]
  have hmem4 : ∀ a ∈ C.Q, unitMonomial C.e a ∈ A₄ := fun a ha => T.emem a ha
  obtain ⟨_, ⟨j, hjΓ, rfl⟩, -, hR'blc⟩ := (hN.charts hV hA₄V hgen4).1 ⟨hR', (le_of_mem_spec hRA₄).trans hRR'⟩
  set Q'' := AddSubmonoid.closure ((C.Q : Set (Fin C.r → ℤ)) ∪ (fun g => g - j) '' Γ) with hQ''
  have hQQ'' : C.Q ≤ Q'' := fun q hq => AddSubmonoid.subset_closure (Or.inl hq)
  have hQM : C.Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' := hQQ''.trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'')
  have hMfg : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'').FG := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation Q'' (fg_closure_union_of_finite C.fg (hΓf.image _))
  have hint : IsInterior (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') α := isInterior_of_le C.gen hQM T.αint.1 T.αint.2
  obtain ⟨-, hT', hnorm⟩ := hToricBaseChange p κ red ee m sb t ph hW K A₄ C.Q C.e α hpu hA₄.1 T 0 K
    (Fin.elim0 : Fin 0 → Kˣ) (algebraicIndependent_empty_type)
    (by
      rw [eq_top_iff]; intro x _
      simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
        ((Fin.elim0 i : Kˣ) : K))) x)
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') ⟨hMfg, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, closure_eq_top_of_le C.gen hQM⟩ (fun q hq => by rw [fin_append_zero]; exact hQM hq)
    (by rw [fin_append_zero]; exact hint)
    C.e (by rw [fin_append_zero, units_map_algebraMap_self])
    (Algebra.adjoin Λ ((A₄ : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial C.e a}))
    (by rw [coe_mapToExtensionField_self]; rfl)
  rw [fin_append_zero] at hT'
  obtain ⟨T'⟩ := hT'
  have h2 := hnorm Q'' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'') (fun q hq => (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hq))
  rw [coe_mapToExtensionField_self] at h2
  have hblc : normalizedBlowupChart A₄ S (unitMonomial C.e j) =
      Algebra.adjoin Λ ((A₄ : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial C.e a}) := by
    unfold normalizedBlowupChart; rw [h2]; exact congrArg _ (adjoin_union_div_unitMonomial_eq hmem4 Γ j)
  rw [hblc] at hR'blc
  set Q' := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' with hQ'def
  set A' := Algebra.adjoin Λ ((A₄ : Set K) ∪ {f | ∃ a ∈ Q', f = unitMonomial C.e a}) with hA'def
  obtain ⟨-, -, hc', -, -, -⟩ := hM p κ red ee m sb t ph hW K A' Q' C.e α hpu T' R' hR'blc
  have hA'R' : A' ≤ R' := le_of_mem_spec hR'blc
  have hmA' : ∀ q ∈ Q', unitMonomial C.e q ∈ R' := fun q hq => hA'R' (Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩))
  have hA₄R : A₄ ≤ R := le_of_mem_spec hRA₄
  have hαR : unitMonomial C.e α ∈ R := hA₄R (hmem4 α T.αint.1)
  have hαrad : unitMonomial C.e α ∈ radicalIn R (pullback X π₀ R) := by
    rw [hradα]; exact SncPrincipalization.subset_radicalIn (Set.singleton_subset_iff.2 hαR) rfl
  obtain ⟨-, nα, hnα⟩ := hαrad
  have hnαR' : (unitMonomial C.e α) ^ nα ∈ pullback X π₀ R' := by rw [hup]; exact spanIn_mono_subalgebra hRR' hnα
  have hMform : ∀ m ∈ M, ∃ q ∈ Q', ∃ u, IsUnitIn R' u ∧ m = u * unitMonomial C.e q := by
    intro m hm
    obtain ⟨hmR', hm0, hmrad⟩ := hM' hm
    obtain ⟨-, N, hN⟩ := hmrad hnαR'
    obtain ⟨c, hc⟩ := ToricResolution.OrderLattice.mem_spanIn_singleton.1 hN
    refine hc' m hmR' hm0 ⟨nα * N, ?_⟩
    rw [unitMonomial_nsmul, pow_mul, ← hc, mul_div_cancel_right₀ _ hm0]; exact c.2
  let E' : Set (Fin C.r → ℤ) := {q | q ∈ Q' ∧ unitMonomial C.e q ∈ spanIn R' M}
  have hE' : IsMonoidIdeal Q' E' := ⟨fun q hq => hq.1, fun a ha b hb =>
    ⟨Q'.add_mem ha.1 hb, by rw [unitMonomial_add, mul_comm]; exact mul_mem_spanIn (hmA' b hb) ha.2⟩⟩
  have hME : spanIn R' M = monomialSpanOfSet R' C.e E' := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset; intro m hm
      obtain ⟨q, hq, u, hu, hmq⟩ := hMform m hm
      rw [hmq]
      refine mul_mem_spanIn hu.1 (Submodule.subset_span ⟨q, ⟨hq, ?_⟩, rfl⟩)
      have : unitMonomial C.e q = u⁻¹ * m := by rw [eq_inv_mul_iff_mul_eq₀ hu.2.1]; exact hmq.symm
      rw [this]; exact mul_mem_spanIn hu.2.2 (Submodule.subset_span hm)
    · apply spanIn_subset_spanIn_of_subset; rintro _ ⟨q, hq, rfl⟩; exact hq.2
  obtain ⟨ha4, -⟩ := hM p κ red ee m sb t ph hW K A₄ C.Q C.e α hpu T R hRA₄
  obtain ⟨s, h, hexp, hgs⟩ := ha4 g hgR hg0
  have hall := hL p κ red ee m sb t ph hW K A₄ A' C.Q Q' C.e α hpu T T' hQM rfl R hRA₄ R' hR'blc hRR' s h hexp E' hE'
    (by rw [← hgs, ← hME]; exact hgM)
  rw [hgs]
  apply sum_mem_spanIn; intro q hq
  have hqQ : q ∈ C.Q := hexp.1 hq
  have hqR : unitMonomial C.e q ∈ R := hA₄R (hmem4 q hqQ)
  have hqMono : unitMonomial C.e q ∈ boundaryMonoid (pullback X π₀) R := by
    refine ⟨hqR, unitMonomial_ne_zero _ _, fun x hx => ?_⟩
    have hx1 : x ∈ radicalIn R {unitMonomial C.e α} := by rw [← hradα]; exact SncPrincipalization.subset_radicalIn hπR hx
    obtain ⟨n, hn⟩ := T.αint.2 q hqQ
    refine mem_radicalIn_singleton_trans hx1 ⟨hαR, n, ?_⟩
    rw [← unitMonomial_nsmul, show n • α = (n • α - q) + q by abel, unitMonomial_add]
    exact mul_mem_spanIn (hA₄R (hmem4 _ hn)) (Submodule.subset_span rfl)
  rw [mul_comm]
  exact mul_mem_spanIn (hexp.2.2 q hq).1
    (Submodule.subset_span ⟨⟨hqR, by rw [hME]; exact hall q hq⟩, hqMono⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialSpanContraction
