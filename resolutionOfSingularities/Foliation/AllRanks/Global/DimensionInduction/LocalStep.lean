import Foliation.AllRanks.Global.DimensionInduction.LocalStepComputations

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep Statement.RationalCharts LocalGoodness Classical

section gen
variable {k L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field L] [Algebra k L]

theorem exists_open_nbhd_containing_finset {W₁ : Model k L} (hW₁ : IsNormalVariety W₁) {A y₁ : Subalgebra k L} (hA : IsAffineChart A)
    (hAy : A ≤ y₁) (T : Finset L) (hT : (T : Set L) ⊆ y₁) :
    ∃ N₁ : Model k L, IsOpenSubspace N₁ W₁ ∧ (y₁ ∈ W₁ → y₁ ∈ N₁) ∧
      ∀ z ∈ N₁, z ∈ W₁ ∧ A ≤ z ∧ (T : Set L) ⊆ z := by
  obtain ⟨sA, hsA⟩ := hA.1
  have hFG : (Algebra.adjoin k ((sA ∪ T : Finset L) : Set L)).FG := ⟨sA ∪ T, rfl⟩
  have hAB : A ≤ Algebra.adjoin k ((sA ∪ T : Finset L) : Set L) := by
    rw [← hsA]; exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  have hTB : (T : Set L) ⊆ Algebra.adjoin k ((sA ∪ T : Finset L) : Set L) := fun x hx =>
    Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Set.mem_union_right _ hx)
  refine ⟨{R ∈ W₁ | Algebra.adjoin k ((sA ∪ T : Finset L) : Set L) ≤ R}, ((ChartProperties.normalVarietyProperties k).above hW₁ hFG).1,
    fun hy => ⟨hy, ?_⟩, fun z hz => ⟨hz.1, hAB.trans hz.2, fun x hx => hz.2 (hTB hx)⟩⟩
  rw [Algebra.adjoin_le_iff]
  intro x hx
  rw [Finset.coe_union, Set.mem_union] at hx
  rcases hx with hx | hx
  · exact hAy (hsA ▸ Algebra.subset_adjoin hx)
  · exact hT hx

theorem isFrameBlowupModel_trans_of_eq {W : Model k L} {β : IdealSheaf k L} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {J : IdealSheaf k L}
    (hJ : IsFrameSupportedIdeal W β J) {W₁ : Model k L} (hW₁eq : W₁ = normalizedBlowup W J) {β₁ : IdealSheaf k L} (hβ₁I : IsCoherentIdeal W₁ β₁)
    (hβ₁ : IsCosupportedIn W₁ β₁ (pullback W β)) {W₂ : Model k L} (h : IsFrameBlowupModel W₁ β₁ W₂) : IsFrameBlowupModel W β W₂ := by
  subst hW₁eq; exact isFrameBlowupModel_trans hW hβ hJ hβ₁I hβ₁ h

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem mem_of_coe_mem_of_toE_eq_inf {y : Subalgebra k K} {R : Subalgebra k E} (hi : Statement.mapToExtension K y = R ⊓ K.toSubalgebra) {q : K}
    (hq : ((q : K) : E) ∈ R) : q ∈ y := by
  have h : ((q : K) : E) ∈ Statement.mapToExtension K y := by rw [hi]; exact ⟨hq, q.2⟩
  obtain ⟨z, hz, hzq⟩ := Subalgebra.mem_map.1 h
  have hzq' : z = q := Subtype.val_injective hzq
  rw [← hzq']; exact hz

theorem listedStructureNearPointOfInputs : ListedStructureNearPointOfInputs K F X π := by
  intro h6 h11 h13 h1a hL6 hS ff hBne hIH w hwK
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hXv : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hFr : Statement.RationalCharts.IsFrame X π ff.model ff.β := (h1a hS ff).2.2.2 hBne
  have hWm : IsNormalizedBlowupModel X π ff.model := hFr.1
  have hWv : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hFr.2.2.1
  have hβπ : IsCosupportedIn ff.model ff.β (pullback X π) := hFr.2.2.2.1
  have hOWX : LiesOver ff.model X := by
    obtain ⟨J₀, hJ₀, -, hWeq, -⟩ := hWm
    rw [hWeq]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ₀).2.1.1
  have hpr : ∀ R ∈ ff.model, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
    obtain ⟨-, -, -, -, h⟩ := hWm; exact h
  have hPidl : IsCoherentIdeal ff.model (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hXv (FrameOfVariety.isOpenIn_self hWv) hOWX hπ).1

  have hwK' : w.pt.R ≤ ff.ξ := hwK
  obtain ⟨⟨hξTW, h1ξT, c, hcW, hcen⟩, -⟩ := w.2
  have hξTV : w.pt.R ∈ ff.Vξ := by
    by_contra hn
    exact one_not_mem_beta_of_mem_bad ff ⟨⟨hξTW, hwK'⟩, hn⟩ h1ξT
  have hξTnB : ¬ ff.IsOverResidualLocus w.pt.R := fun h =>
    h (Submodule.subset_span ⟨w.pt.R, hξTW, ⟨le_rfl, subset_rfl⟩, h1ξT⟩)

  let I : Finset (Fin ff.numEquations) := Finset.univ.filter (fun i => ff.equations i ∈ nonUnits w.pt.R)
  let e : Fin I.card ↪ Fin ff.numEquations :=
    ⟨fun j => (I.equivFin.symm j : Fin ff.numEquations), fun a b h => I.equivFin.symm.injective (Subtype.ext h)⟩
  have he' : ∀ i : I, e (I.equivFin i) = i := by
    intro i
    show ((I.equivFin.symm (I.equivFin i) : I) : Fin ff.numEquations) = i
    rw [Equiv.symm_apply_apply]
  have he : ∀ i, i ∈ Set.range e ↔ ff.equations i ∈ nonUnits w.pt.R := by
    intro i
    constructor
    · rintro ⟨j, rfl⟩; exact (Finset.mem_filter.1 (I.equivFin.symm j).2).2
    · intro h
      exact ⟨I.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, he' ⟨i, _⟩⟩

  obtain ⟨g₀, hg₀, hPc⟩ := hpr c hcW
  obtain ⟨A, fπ, g, Sβ, hA, hAW, hcA, hξTA, hfπA, hPgen, hSβA, hβgen, hgA, hgU, hgV⟩ :=
    exists_chart_principal_near_centre hWv hPidl hβ ff.isOpenIn_adaptedNbhd hcW hcen.1 hξTV hg₀ hPc
  have hAc : A ≤ c := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hcA).2.1

  let P : EtaleSpreading.StrongVGPoint K F X π :=
    ⟨ff.model, ff.isNormalizedBlowupModel, ff.isNormalVariety, ff.ξ, ff.hξ, ff.numEquations, ff.equations, ff.rootDegree, ff.roots, ff.fπ, ff.hfπ, ff.isStronglyVeryGood_atCenter⟩
  have hAd : EtaleSpreading.IsAdaptedNbhd P ff.Vξ := ⟨ff.isOpenIn_adaptedNbhd, ff.mem_adaptedNbhd, ff.adapted⟩
  have hvgT := (h13 hS P ff.Vξ hAd w.pt.R hξTV).2 I.card e he fπ (hPgen w.pt.R hξTA)

  obtain ⟨ups, n', hups, W₁, y₁, R, r, m₁, x', σ, M, G₁, fπ₁, hW₁B, hy₁, hcen₁, hm₁, hi, hx'R, hσR, hform,
      hG₁, hfπ₁, hvg₁, hiii, hiv⟩ :=
    h6 hS ff.model ff.β hFr w (ff.equations ∘ e) (ff.roots ∘ e) ff.rootDegree A fπ hA hAW ⟨c, hcA, hcen⟩ hfπA hPgen hvgT {g} Sβ
      (fun g' hg' => by rw [Finset.mem_singleton.1 hg']; exact ⟨hgA, hgU⟩) hSβA hβgen
  obtain ⟨u, -, hu'R, eg, hgeq⟩ := hiv g (Finset.mem_singleton_self g)
  have hg0 : g ≠ 0 := hgU.2.1
  have hgE0 : ((g : K) : E) ≠ 0 := fun h => hg0 (by exact_mod_cast h)

  obtain ⟨J, hJB, hW₁eq⟩ := id hW₁B
  have hW₁v : IsNormalVariety W₁ := (Seeing.isFrameBlowupModel_isVariety_modif hWv hW₁B).1
  have hOW₁ : LiesOver W₁ ff.model := (Seeing.isFrameBlowupModel_isVariety_modif hWv hW₁B).2.1
  have hW₁m : IsNormalizedBlowupModel X π W₁ := by rw [hW₁eq]; exact isNormalizedBlowupModel_nbl_of_isFrameSupportedIdeal hXv hπ hWm hWv hβ hβπ hJB
  have hy₁loc : IsLocalSubalgebra y₁ := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW₁v hy₁
  have hdc : Dominates y₁ c := by
    obtain ⟨R₀, hR₀, hd⟩ := hOW₁ y₁ hy₁
    have h := (ChartProperties.valuationPointAxioms k).cen_uniq hWv hR₀ hcW (FrameOfVariety.centre_of_dominates hcen₁ hd) hcen
    rw [← h]; exact hd
  have hy₁B : ff.IsOverResidualLocus y₁ := one_not_mem_pull_of_centre hWv hβ hW₁v hOW₁ w hy₁ hcen₁
  have hy₁Z : (1 : K) ∉ pullback X π y₁ := overCentre_of_overBad hXv hπ hWv hOWX hβ hβπ hW₁v hOW₁ hy₁ hy₁B
  have hy₁ξ : y₁ ≤ ff.ξ := le_trans hcen₁.1 hwK'
  have hξTW₁ : w.pt.R ∈ W₁ := by
    rw [hW₁eq]; exact ((offB_iff_of_isFrameSupportedIdeal hWv hβ hJB _).2 ⟨hξTW, h1ξT⟩).1

  choose! cb hcbR hcbeq using hiii
  have hqE : ∀ b ∈ Sβ, (((b ^ (m₁ * ∑ l, eg l) / g ^ m₁ : K)) : E) ∈ R := by
    intro b hbS
    have h := pow_div_pow_monomial_mem hx'R (hcbR b hbS) (hcbeq b hbS) hu'R eg hgeq hgE0 m₁
    push_cast
    exact h
  have hTy₁ : ((Sβ.image (fun b => b ^ (m₁ * ∑ l, eg l) / g ^ m₁) : Finset K) : Set K) ⊆ y₁ := by
    intro q hq
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.1 hq
    exact mem_of_coe_mem_of_toE_eq_inf hi (hqE b hbS)
  obtain ⟨N₁, hN₁o, hy₁N₁, hN₁⟩ := exists_open_nbhd_containing_finset hW₁v hA (hAc.trans hdc.1) _ hTy₁
  have hN₁off : ∀ z ∈ N₁, ¬ ff.IsOverResidualLocus z → z ∈ ff.Vξ := by
    intro z hz hzB
    obtain ⟨hzW₁, hAz, hTz⟩ := hN₁ z hz
    have h1 : (1 : K) ∈ pullback ff.model ff.β z := not_not.1 hzB
    rw [hW₁eq] at hzW₁
    obtain ⟨hzW, h1z⟩ := (offB_iff_of_isFrameSupportedIdeal hWv hβ hJB z).1 ⟨hzW₁, h1⟩
    have hzA : z ∈ spec A := (ChartProperties.normalVarietyProperties k).chart_mem hWv hAW hzW hAz
    have hzloc : IsLocalSubalgebra z := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hWv hzW
    obtain ⟨b, hbS, hbU⟩ : ∃ b ∈ Sβ, IsUnitIn z b := by
      by_contra hno
      push_neg at hno
      have hsub : (Sβ : Set K) ⊆ nonUnits z := fun b hb => ⟨hAz (hSβA b hb), hno b hb⟩
      rw [hβgen z hzA] at h1z
      exact (Curves.GlobalStep.spanIn_subset_nonUnits hzloc le_rfl hsub h1z).2 (Curves.GlobalStep.isUnitIn_one z)
    have hqz : b ^ (m₁ * ∑ l, eg l) / g ^ m₁ ∈ z := hTz (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hbS))
    have hgz : g ∈ z := hAz hgA
    have hgU' : IsUnitIn z g := by
      refine ⟨hgz, hg0, ?_⟩
      have hm1 : m₁ - 1 + 1 = m₁ := Nat.sub_add_cancel hm₁
      have hgm : g ^ m₁ = g ^ (m₁ - 1) * g := by rw [← pow_succ, hm1]
      have hb0 : b ≠ 0 := hbU.2.1
      have heq : g⁻¹ = g ^ (m₁ - 1) * (b ^ (m₁ * ∑ l, eg l) / g ^ m₁) * b⁻¹ ^ (m₁ * ∑ l, eg l) := by
        rw [hgm, inv_pow]
        field_simp
      rw [heq]
      exact z.mul_mem (z.mul_mem (z.pow_mem hgz _) hqz) (z.pow_mem hbU.2.2 _)
    exact hgV z hzA hgU'

  obtain ⟨⟨Vy, hVyo, hy₁Vy, hVyad⟩, -⟩ :=
    h11 hS W₁ y₁ G₁ (Fin.append x' σ) m₁ fπ₁ hW₁m hW₁v hy₁ hfπ₁ hvg₁
  have hV₁o : IsOpenSubspace (Vy ∩ N₁) W₁ := (ChartProperties.normalVarietyProperties k).inter hVyo hN₁o
  have hV₁ad : IsAdaptedToKummerRoots K F X π (Vy ∩ N₁) (Fin.append x' σ) m₁ :=
    EtaleSpreading.isAdapted_of_subset hVyad Set.inter_subset_left
  have hy₁V₁ : y₁ ∈ Vy ∩ N₁ := ⟨hy₁Vy, hy₁N₁ hy₁⟩

  let ff₁ : FrameData K F X π :=
    { model := W₁, isNormalizedBlowupModel := hW₁m, isNormalVariety := hW₁v, ξ := y₁, hξ := hy₁, numEquations := r + I.card, equations := G₁, rootDegree := m₁,
      roots := Fin.append x' σ, fπ := fπ₁, hfπ := hfπ₁, isStronglyVeryGood_atCenter := hvg₁, Vξ := Vy ∩ N₁, isOpenIn_adaptedNbhd := hV₁o,
      mem_adaptedNbhd := hy₁V₁, adapted := hV₁ad,
      adaptedNbhd_eq_of_numEquations_eq_zero := fun h => by
        exfalso
        obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K y₁) (Fin.append x' σ) m₁)
        obtain ⟨i, -⟩ := (hV₁ad.2.2.1 y₁ hy₁V₁ M₀ hM₀).2 hy₁Z
        exact (Fin.cast h i).elim0 }

  obtain ⟨W₂, V₂, La₂, -, hy₁W₂, hTy₁, hLP₂, hY₂⟩ := hIH ff₁ hW₁B hy₁ξ hy₁B

  have hnot₁ : ∀ R' ∈ W₁, ¬ ff.IsOverResidualLocus R' → ¬ ff₁.IsOverResidualLocus R' := by
    intro R' hR' hn h
    exact h (Submodule.subset_span ⟨R', hR', ⟨le_rfl, subset_rfl⟩,
      one_mem_innerBadIdeal (V₁ := Vy ∩ N₁) hWv hβ hW₁v hOW₁ hy₁ hy₁B hR' (not_not.1 hn)⟩)

  have hpullβ : pullback ff.model ff.β y₁ = spanIn y₁ (Sβ : Set K) := by
    rw [(ChartProperties.idealSheafAxioms k).pull_at hWv hcW hy₁loc hdc, hβgen c hcA, FrameOfVariety.spanIn_spanIn_of_le hdc.1]
  have h6a' : ∀ s ∈ Sβ, ∀ l : Fin r, s ^ m₁ / G₁ (Fin.castAdd I.card l) ∈ y₁ := by
    intro s hs l
    apply mem_of_coe_mem_of_toE_eq_inf hi
    have h := pow_div_pow_mem_of_eq_prod_mul hx'R (hcbR s hs) (hcbeq s hs) m₁ l
    have hG : ((G₁ (Fin.castAdd I.card l) : K) : E) = x' l ^ m₁ := by rw [hG₁, Fin.append_left]
    push_cast
    rw [hG]; exact h
  let CF : FrameChangeData K F X π ff ff₁ :=
    { ξT := w.pt.R, nonunitIndices := I, numCoords := r, coords := x', σ := fun i => σ (I.equivFin i),
      normalizedRoots := fun i => n' (I.equivFin i), unitFactor := fun i => ups (I.equivFin i), exponents := fun i => M (I.equivFin i),
      innerRootDegree := m₁, innerRootDegree_eq := rfl, innerNumEquations_eq := rfl,
      mem_nonunitIndices_iff := fun i => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩,
      hξT := ⟨hξTV, hξTnB, mem_open_of_le hW₁v hV₁o hy₁V₁ hξTW₁ hcen₁.1, hcen₁.1⟩,
      unitFactor_spec := fun i => by
        have h := hups (I.equivFin i)
        rw [Function.comp_apply, he' i] at h
        exact h,
      kummerRatio_eq_monomial := fun i => hform (I.equivFin i),
      innerEquation_eq_pow_coords := fun l => by
        show ((G₁ (Fin.castAdd I.card l) : K) : E) = x' l ^ m₁
        rw [hG₁, Fin.append_left],
      hG₁σ := fun i => by
        show ((G₁ (Fin.natAdd r (I.equivFin i)) : K) : E) = σ (I.equivFin i) ^ m₁
        rw [hG₁, Fin.append_right],
      pull_β_eq_spanIn := ⟨Sβ, hpullβ, fun s hs l => h6a' s hs l⟩,
      isFrameBlowupModel_innerModel := hW₁B,
      mem_adaptedNbhd_of_not_isOverResidualLocus := fun R' hR' hn => hN₁off R' hR'.2 hn,
      isOverResidualLocus_of_inner_isOverResidualLocus := fun R' hR' h => by
        by_contra hn
        exact hnot₁ R' hR' hn h }
  have hW₂B : IsFrameBlowupModel ff.model ff.β W₂ := by
    by_cases hB₁ : ff₁.residualLocus.Nonempty
    · have hFr₁ := (h1a hS ff₁).2.2.2 hB₁
      exact isFrameBlowupModel_trans_of_eq hWv hβ hJB hW₁eq hFr₁.2.2.1
        (isCosupportedIn_innerBadIdeal (V₁ := Vy ∩ N₁) hWv hβ hW₁v hOW₁ hy₁ hy₁B) (hTy₁.1 hB₁).1
    · rw [Set.not_nonempty_iff_eq_empty] at hB₁
      rw [(hTy₁.2 hB₁).1]; exact hW₁B
  have hV₂o : IsOpenSubspace V₂ W₂ := by
    by_cases hB₁ : ff₁.residualLocus.Nonempty
    · exact (hTy₁.1 hB₁).2.1
    · rw [Set.not_nonempty_iff_eq_empty] at hB₁
      obtain ⟨hW₂eq, hV₂⟩ := hTy₁.2 hB₁
      rw [hW₂eq]; exact ⟨hV₂.1.trans hV₁o.1, hV₂.2⟩
  have hV₂off : ∀ R' ∈ V₂, ¬ ff.IsOverResidualLocus R' → R' ∈ ff.Vξ := by
    intro R' hR' hn
    obtain ⟨J₂, hJ₂B, hW₂eq⟩ := id hW₂B
    have hR'W₂ := hV₂o.1 hR'
    rw [hW₂eq] at hR'W₂
    obtain ⟨hR'W, h1R'⟩ := (offB_iff_of_isFrameSupportedIdeal hWv hβ hJ₂B R').1 ⟨hR'W₂, not_not.1 hn⟩
    have hR'W₁ : R' ∈ W₁ := by rw [hW₁eq]; exact ((offB_iff_of_isFrameSupportedIdeal hWv hβ hJB R').2 ⟨hR'W, h1R'⟩).1
    have hn₁ : ¬ ff₁.IsOverResidualLocus R' := hnot₁ R' hR'W₁ hn
    have hR'V₁ : R' ∈ Vy ∩ N₁ := by
      by_cases hB₁ : ff₁.residualLocus.Nonempty
      · exact (hTy₁.1 hB₁).2.2 R' hR' hn₁
      · rw [Set.not_nonempty_iff_eq_empty] at hB₁
        exact (hTy₁.2 hB₁).2.1 hR'
    exact hN₁off R' hR'V₁.2 hn
  obtain ⟨-, -, hLPw⟩ := hL6 hS ff ff₁ CF W₂ V₂ La₂ hTy₁ hLP₂ hW₂B hV₂off

  have hW₂v : IsNormalVariety W₂ := (Seeing.isFrameBlowupModel_isVariety_modif hWv hW₂B).1
  have hW₂mod := FrameOfVariety.isModel_of_isFrameBlowupModel hWv hβ hW₂B
  have hy₁top : y₁ ≠ ⊤ := ne_top_of_overBad ff hy₁B
  obtain ⟨hIcl, -⟩ := (ChartProperties.idealSheafAxioms k).closure hW₂v hy₁W₂ hy₁top
  have hOopen := FrameOfVariety.isOpen_tube hWv hβ hW₂mod hIcl
  have hwO : w ∈ tube ff.model ff.β
      {R' | R' ∈ W₂ ∧ (1 : K) ∉ ({f | f ∈ R' ∧ (R' ≤ y₁ → f ∈ nonUnits y₁)} : Set K)} :=
    ⟨y₁, ⟨hy₁W₂, fun h => (h.2 le_rfl).2 (Curves.GlobalStep.isUnitIn_one y₁)⟩, hcen₁⟩
  have hOV : tube ff.model ff.β
      {R' | R' ∈ W₂ ∧ (1 : K) ∉ ({f | f ∈ R' ∧ (R' ≤ y₁ → f ∈ nonUnits y₁)} : Set K)} ⊆ tube ff.model ff.β V₂ := by
    rintro w' ⟨R', ⟨hR'W₂, hR'1⟩, hc⟩
    refine ⟨R', hY₂ R' hR'W₂ ?_, hc⟩
    by_contra hle
    exact hR'1 ⟨R'.one_mem, fun h => absurd h hle⟩
  have : CompactSpace (AnalyticFrameLocus ff.model ff.β) := FrameOfVariety.compactSpace_LT hWv hβ
  have : T2Space (AnalyticFrameLocus ff.model ff.β) := FrameOfVariety.t2Space_LT hWv hβ
  obtain ⟨N, hN, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (hOopen.mem_nhds hwO)
  refine ⟨N, hN, hNc.isCompact, W₂, V₂, frameChangeList K F X π CF La₂, hBne, hW₂B,
    ⟨fun _ => ⟨hW₂B, hV₂o, hV₂off⟩, fun h => absurd h (Set.nonempty_iff_ne_empty.1 hBne)⟩, hLPw, ?_⟩
  exact Filter.mem_of_superset ((hOopen.mem_nhdsSet).2 hNO) hOV

end Foliation.AllRanks.Global.DimensionInduction
