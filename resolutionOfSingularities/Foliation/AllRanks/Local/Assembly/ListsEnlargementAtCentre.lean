import Foliation.AllRanks.Local.Assembly.FrameIdealInMonomialIdeal

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep Curves.Local.Derivations

theorem enlargedListsAtCentre (n ρ : ℕ) : EnlargedListsAtCentre.{u} n ρ := by
  intro k Ω E _ _ _ _ _ _ _ D hV s AX hc hs π hπ W β hF AK w hw hL fπ hfπ hpull hVG
  classical
  have hVB : D.IsValidWithoutGoodOrDensity n ρ := hV.1.toIsValidWithoutGoodOrDensity
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hc hs
  have hWv : IsNormalVariety W := hF.2.1
  obtain ⟨hAKc, hspec, ⟨R₀, hR₀, hcR₀⟩, -, -, hρ⟩ := id hL
  have hR₀W : R₀ ∈ W := hspec hR₀
  have hAKR₀ : AK ≤ R₀ := by
    obtain ⟨p, -, rfl⟩ := id hR₀
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huniq : ∀ R ∈ W, w.HasCenter R → R = R₀ := fun R hR hcR => centre_unique_of_isVariety hWv hR hR₀W hcR hcR₀
  obtain ⟨Sβ, hSfin, hSA, -, hSβ⟩ := hF.2.2.1 AK hAKc hspec
  have hβR₀ : β R₀ = spanIn R₀ Sβ := hSβ R₀ hR₀
  have hβsub : ∀ f ∈ β R₀, f ∈ R₀ := by
    intro f hf
    rw [hβR₀] at hf
    exact Submodule.span_induction (p := fun f _ => f ∈ R₀) (fun x hx => hAKR₀ (hSA hx)) R₀.zero_mem
      (fun _ _ _ _ h1 h2 => R₀.add_mem h1 h2) (fun r x _ h => by
        show (r : D.K) * x ∈ R₀
        exact R₀.mul_mem r.2 h) hf
  have hwL : idealNorm W β w = Real.exp (-1) := hw.2
  have hvβ : ∀ f ∈ β R₀, w.v f ≤ Real.exp (-1) := by
    intro f hf
    rw [← hwL]
    unfold idealNorm
    refine le_csSup ⟨1, ?_⟩ ⟨R₀, hR₀W, hcR₀, f, hf, rfl⟩
    rintro t ⟨R, hR, hcR, f', hf', rfl⟩
    obtain rfl := huniq R hR hcR
    exact (hcR.2 f' (hβsub f' hf')).1
  have hsmall : ∀ x ∈ Sβ, w.v x < 1 := by
    intro x hx
    have : x ∈ β R₀ := by rw [hβR₀]; exact Submodule.subset_span hx
    exact (hvβ x this).trans_lt (by
      have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this)

  obtain ⟨J, -, -, hWJ, -⟩ := hF.1
  have hR₀n : R₀ ∈ normalizedBlowup (spaceOfAffineCharts AX) J := hWJ ▸ hR₀W
  obtain ⟨R', hR'X, -, -, -, -, -, -, hdom⟩ := hR₀n
  have hf0 : (fπ : E) ≠ 0 := by
    obtain ⟨⟨sX, -, -, hsX, hXeq⟩, -⟩ := hXv
    have hR'X' := hR'X
    rw [hXeq] at hR'X'
    obtain ⟨A'', hA''s, hR'A''⟩ := Set.mem_iUnion₂.1 hR'X'
    have hsub : spec A'' ⊆ spaceOfAffineCharts AX := by
      rw [hXeq]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA''s
    obtain ⟨Sπ, -, -, ⟨f, hfS, hfne⟩, hSπ⟩ := hπ A'' (hsX A'' hA''s) hsub
    have hfπR' : f ∈ π R' := by rw [hSπ R' hR'A'']; exact Submodule.subset_span hfS
    have hfpull : f ∈ pullback (spaceOfAffineCharts AX) π R₀ := Submodule.subset_span ⟨R', hR'X, hdom, hfπR'⟩
    rw [hpull R₀ hR₀] at hfpull
    intro h0
    have hz : fπ = 0 := Subtype.ext h0
    rw [hz] at hfpull
    have : f ∈ (Submodule.span R₀ {(0 : D.K)} : Set D.K) := hfpull
    rw [Submodule.span_singleton_eq_bot.2 rfl] at this
    exact hfne this

  let toA : D.K → D.A := fun x => if h : (x : E) ∈ D.A then ⟨x, h⟩ else 0
  have htoA : ∀ x ∈ AK, ((toA x : D.A) : E) = x := fun x hx => by
    simp [toA, mem_A_of_isLinkedToModel hL hx]
  have hρA : ∀ x ∈ AK, ‖D.ρ (toA x)‖ = w.v x := by
    intro x hx
    have h1 := hρ (toA x) (by rw [htoA x hx]; exact x.2)
    rw [h1]; congr 1; exact Subtype.ext (htoA x hx)

  choose s1 hs1 hs1i using exists_mul_root_isIntegral hVB
  obtain ⟨g₁, hg₁, hg₁1⟩ := exists_norm_rho_lt_one hVB
  obtain ⟨-, a, ha, hVGM⟩ := hVG
  obtain ⟨xv, yv, hxv, hyv, hfv⟩ := exists_generator_eq_ratio_mul_monomial hVB fπ.2 hf0 a hVGM
  let T := hSfin.toFinset
  let TM := T.filter (fun x => toA x ∉ D.supportPrime)
  let TD := T.filter (fun x => toA x ∈ D.supportPrime)
  let Mon' : Finset D.A := D.monomials ∪ TM.image toA ∪ Finset.univ.image s1 ∪ {g₁, xv, yv}
  let Pos' : Finset ℝ := D.positiveValues ∪ TM.image (fun x => D.residueValue (toA x)) ∪ {D.residueValue g₁}
  let Div' : Finset D.A := D.divisorEquations ∪ TD.image toA
  have hTM : ∀ x ∈ TM, x ∈ Sβ ∧ toA x ∉ D.supportPrime := fun x hx => by
    simp only [TM, T, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact hx
  have hMonP : ∀ b ∈ Mon', b ∉ D.supportPrime := by
    intro b hb
    simp only [Mon', Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, true_and] at hb
    rcases hb with ((h | ⟨x, hx, rfl⟩) | ⟨i, rfl⟩) | (rfl | rfl | rfl)
    · exact hVB.monomials_not_mem_supportPrime b h
    · exact (hTM x hx).2
    · exact hs1 i
    · exact hg₁
    · exact hxv
    · exact hyv
  have hPosP : ∀ γ ∈ Pos', γ ∈ divisibleValueGroup D.residueField ∧ 0 < γ := by
    intro γ hγ
    simp only [Pos', Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hγ
    rcases hγ with (h | ⟨x, hx, rfl⟩) | rfl
    · exact hVB.positiveValues_mem_divisibleValueGroup γ h
    · obtain ⟨hxS, hxp⟩ := hTM x hx
      refine ⟨w_mem_divisibleValueGroup_of_not_mem_supportPrime hVB hxp, w_pos_of_norm_rho_lt_one hVB hxp ?_⟩
      rw [hρA x (hSA hxS)]; exact hsmall x hxS
    · exact ⟨w_mem_divisibleValueGroup_of_not_mem_supportPrime hVB hg₁, w_pos_of_norm_rho_lt_one hVB hg₁ hg₁1⟩
  have hDivP : ∀ b ∈ Div', b ∈ D.supportPrime := by
    intro b hb
    simp only [Div', Finset.mem_union, Finset.mem_image] at hb
    rcases hb with h | ⟨x, hx, rfl⟩
    · exact hVB.divisorEquations_mem_supportPrime b h
    · simp only [TD, Finset.mem_filter] at hx; exact hx.2
  have hV' : (D.withLists Mon' Pos' Div').IsValid n ρ :=
    ⟨{ toIsValidWithoutGoodOrDensity := { hVB with monomials_not_mem_supportPrime := hMonP, positiveValues_mem_divisibleValueGroup := hPosP, divisorEquations_mem_supportPrime := hDivP }, isFreeStronglyGoodAfterKummer := hV.1.isFreeStronglyGoodAfterKummer }, hV.2⟩
  have hConv : (D.withLists Mon' Pos' Div').StandingConventions := by
    refine ⟨fun i => ⟨s1 i, ?_, hs1i i⟩, ⟨g₁, ?_, hg₁1, ?_⟩⟩
    · show s1 i ∈ Mon'
      simp only [Mon', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    · show g₁ ∈ Mon'; simp [Mon']
    · show D.residueValue g₁ ∈ Pos'; simp [Pos']
  refine ⟨Mon', Pos', Div', ?_, ?_, ?_, hV', hConv, fun C hR => ?_⟩
  · intro b hb; simp [Mon', hb]
  · intro b hb; simp [Pos', hb]
  · intro b hb; simp [Div', hb]

  have hC := hR.1
  have hA := hR.2.1
  obtain ⟨-, -, -, -, -, -, hPos, hMon, hDiv, -⟩ := hA
  have hL' : IsLinkedToModel (D.withLists Mon' Pos' Div') W AK w := hL
  have hgen : ∀ x ∈ Sβ, ∃ g : C.R, ((x : D.K) : E) = (∏ i, C.xPrimeE i) * (g : E) := by
    intro x hx
    have hxA := hSA hx
    have hxT : x ∈ T := hSfin.mem_toFinset.2 hx
    by_cases hp : toA x ∈ D.supportPrime
    · have hmem : toA x ∈ Div' := by
        simp only [Div', Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨x, by simp only [TD, Finset.mem_filter]; exact ⟨hxT, hp⟩, rfl⟩
      obtain ⟨g, hg⟩ := hDiv (toA x) hmem
      exact ⟨g, by rw [← htoA x hxA]; exact hg⟩
    · have hxTM : x ∈ TM := by simp only [TM, Finset.mem_filter]; exact ⟨hxT, hp⟩
      have hm : toA x ∈ Mon' := by
        simp only [Mon', Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inr ⟨x, hxTM, rfl⟩))
      have hpos : D.residueValue (toA x) ∈ Pos' := by
        simp only [Pos', Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨x, hxTM, rfl⟩)
      obtain ⟨g, hg⟩ := mem_monomialIdeal_of_unitMon_pos C hC hR.2.1 (toA x) (hMon _ hm) (hPos _ hpos)
      exact ⟨g, by rw [← htoA x hxA]; exact hg⟩
  have hBeta : C.FrameIdealInMonomialIdeal W β w := by
    intro R hRW hcR f hf
    obtain rfl := huniq R hRW hcR
    rw [hβR₀] at hf
    exact spanIn_mem_monomialIdeal C hC hL' hR₀ hcR₀ Sβ hgen f hf
  refine ⟨hBeta, fun _ W₁ _ y₁ _ hcy hS => ?_⟩

  have hmemy : ∀ x : D.K, ((x : E) ∈ C.R) → x ∈ y₁ := by
    intro x hxR
    have hxE : (x : E) ∈ (Statement.mapToExtension D.K y₁ : Set E) := by
      rw [hS]
      refine ⟨⟨hxR, ?_⟩, x.2⟩
      show (x : E) ∈ C.chartGaloisExtension
      exact C.chartGaloisExtension.algebraMap_mem x
    obtain ⟨x', hx', he⟩ := Subalgebra.mem_map.1 hxE
    have : x' = x := Subtype.ext he
    rwa [this] at hx'
  have hR₀y : R₀ ≤ y₁ := fun x hx => hmemy x (centreLocalRing_le_chart C hC hL' hR₀ hcR₀ x hx)
  have hdomy : Dominates y₁ R₀ := dominates_of_centre_le hcR₀ hcy hR₀y
  have hfy : fπ ∈ y₁ := hR₀y (hAKR₀ hfπ)
  have e1 : pullback (spaceOfAffineCharts AX) π y₁ = spanIn y₁ (π R') :=
    Compat.Algebra.LogOrder.pullback_eq_spanIn_of_dominates (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hXv (isLocalSubalgebra_of_centre hcy) hR'X
      (Compat.Algebra.LogOrder.dominates_trans hdomy hdom)
  have e2 : pullback (spaceOfAffineCharts AX) π R₀ = spanIn R₀ (π R') :=
    Compat.Algebra.LogOrder.pullback_eq_spanIn_of_dominates (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hXv (isLocalSubalgebra_of_centre hcR₀) hR'X hdom
  have hpull₁ : pullback (spaceOfAffineCharts AX) π y₁ = spanIn y₁ {fπ} := by
    rw [e1, ← spanIn_spanIn_of_le hR₀y, ← e2, hpull R₀ hR₀, spanIn_spanIn_of_le hR₀y]
  have hfβ : fπ ∈ β R₀ := by
    have h1 : fπ ∈ pullback (spaceOfAffineCharts AX) π R₀ := by rw [hpull R₀ hR₀]; exact Submodule.subset_span rfl
    have h2 := hF.2.2.2.1 R₀ hR₀W h1
    rwa [hF.2.2.2.2 R₀ hR₀W] at h2
  obtain ⟨g, hg⟩ := hBeta R₀ hR₀W hcR₀ fπ hfβ
  have hxvM : xv ∈ Mon' := by simp [Mon']
  have hyvM : yv ∈ Mon' := by simp [Mon']
  obtain ⟨a', ha', hM⟩ := unitMonomialGenerator_at_normalisation hV'.1.toIsValidWithoutGoodOrDensity C hR y₁ hS (fπ : E) fπ.2 xv yv hxvM hyvM a ha hfv
    ⟨g, hg⟩
  exact ⟨fπ, hfy, hpull₁, a', ha', hM⟩

end Foliation.AllRanks.Local.Assembly
