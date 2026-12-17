import Foliation.AllRanks.Global.EtaleSpreading.EmptyDataNormalisation

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem mem_base_of_offCentre [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {W : Model k K} (hW : IsNormalizedBlowupModel X π W)
    {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ pullback X π R) : R ∈ X ∧ (1 : K) ∈ π R := by
  obtain ⟨J, hJ, hcos, rfl, -⟩ := hW
  have hWv : IsNormalVariety (normalizedBlowup X J) := ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ).1
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hWv hR
  obtain ⟨R₁, hR₁, j, hj, hj0, A₁, hA₁, hEA₁, hdom⟩ := hR
  have hopen : IsOpenSubspace X X := Seeing.isOpenIn_self hX
  have hπ1 : (1 : K) ∈ π R₁ := by
    by_contra hn
    obtain ⟨hsub, hsp, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopen hπ hR₁
    have hnu : π R₁ ⊆ nonUnits R := by
      intro f hf
      apply hdom.2
      refine ⟨hsub hf, fun hu => hn (one_mem_of_mem_of_isUnitIn hsp hf hu)⟩
    have hpa : pullback X π R = spanIn R (π R₁) := (ChartProperties.idealSheafAxioms k).pull_at hX hR₁ hRl hdom
    rw [hpa] at h1
    have h1' : (1 : K) ∈ spanIn R (nonUnits R) := Submodule.span_mono hnu h1
    rw [(ChartProperties.subalgebraSpectrumProperties k).nonU_add hRl] at h1'
    exact h1'.2 ⟨R.one_mem, one_ne_zero, by simp⟩
  obtain ⟨-, n, hn⟩ := hcos R₁ hR₁ hπ1
  rw [one_pow] at hn
  obtain ⟨hJO, hsp, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopen hJ hR₁
  have h1J : (1 : K) ∈ J R₁ := by rw [← hsp]; exact hn
  have hR₁W : R₁ ∈ normalizedBlowup X J := by
    refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ hX hJ hR₁).2 ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hxO : x ∈ R₁ := hJO hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x, hxO⟩, by simp [Subalgebra.smul_def]⟩
    · rw [← hsp]; exact Submodule.span_mono (Set.singleton_subset_iff.2 h1J)
  have hRW : R ∈ normalizedBlowup X J := ⟨R₁, hR₁, j, hj, hj0, A₁, hA₁, hEA₁, hdom⟩
  obtain ⟨V, hV, hVd⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hRl
  have heq : R = R₁ := hWv.2 R hRW R₁ hR₁W V hV hVd (Localizations.dominates_trans hVd hdom)
  subst heq
  exact ⟨hR₁, hπ1⟩

theorem logDer_eq_of_isEmpty {O : Subalgebra k E} {ι ι' : Type*} [IsEmpty ι] [IsEmpty ι'] (x : ι → O) (x' : ι' → O) :
    CodimOne.PowerSeries.logDerivations k O x = CodimOne.PowerSeries.logDerivations k O x' :=
  Submodule.ext fun D => ⟨fun _ => fun i => isEmptyElim i, fun _ => fun i => isEmptyElim i⟩

theorem ggAt_of_isEmpty {O : Subalgebra k E} {ι ι' : Type*} [IsEmpty ι] [IsEmpty ι'] (x : ι → O) (x' : ι' → O)
    (h : IsFreeStronglyGoodAt K F O x) : IsFreeStronglyGoodAt K F O x' := by
  have hT : logFoliationOn K F O x = logFoliationOn K F O x' := by
    unfold logFoliationOn; rw [logDer_eq_of_isEmpty x x']
  unfold IsFreeStronglyGoodAt; rw [← hT]; exact h

theorem normalisationGood_of_isEmpty (O : Subalgebra k E) (n : Fin 0 → E) (hreg : IsRegularLocalRing O)
    (hG : IsFreeStronglyGoodAt K F O (fun i : Fin 0 => i.elim0)) :
    ∃ _ : IsRegularLocalRing O, ∃ nb : {i : Fin 0 // (n i)⁻¹ ∉ O} → O,
      (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt K F O nb := by
  haveI : IsEmpty {i : Fin 0 // (n i)⁻¹ ∉ O} := ⟨fun i => i.1.elim0⟩
  refine ⟨hreg, fun i => i.1.elim0, fun i => i.1.elim0, ?_, ggAt_of_isEmpty _ _ hG⟩
  exact (Statement.Restated.isPartOfRegularSystem_iff _).2 ⟨fun i => i.1.elim0, fun i => i.1.elim0, linearIndependent_empty_type⟩

variable (K F X π)

theorem adaptedNbhd_offCentre_of_isEmpty (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (h0 : P.numEquations = 0) :
    IsAdaptedNbhd P (offZ K X π P.model) := by
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hreg : ∀ R ∈ X, IsRegularLocalRing R := hS.2.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hGG : ∀ R ∈ X, (1 : K) ∈ π R → IsFreeStronglyGoodAt K F (Statement.mapToExtension K R) (fun i : Fin 0 => i.elim0) := hS.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W, hMod, hWv, y, hy, r', G, m, n, fπ, hfπ, hvg⟩ := P
  dsimp only at h0
  subst h0
  show IsOpenSubspace (offZ K X π W) W ∧ y ∈ offZ K X π W ∧ IsAdaptedToKummerRoots K F X π (offZ K X π W) n m
  have hm : 0 < m := hvg.1.1.1
  have hWX : LiesOver W X := over_of_isNormalizedBlowupModel hX hMod
  have hP : IsCoherentIdeal W (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hX (Seeing.isOpenIn_self hWv) hWX hπ).1
  refine ⟨((ChartProperties.idealSheafAxioms k).unit_open (Seeing.isOpenIn_self hWv) hP).1, ?_, ?_⟩
  ·
    refine ⟨hy, ?_⟩
    have hpt : IsPoint y := Seeing.isPoint_of_mem_isVariety hWv hy
    have hfπ0 : fπ ≠ 0 := by
      intro hf0
      obtain ⟨J, -, -, -, hprinc⟩ := hMod
      obtain ⟨g, hg0, hg⟩ := hprinc y hy
      have hgm : g ∈ spanIn y {g} := Submodule.subset_span (Set.mem_singleton g)
      rw [← hg, hfπ, hf0] at hgm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgm
      rw [smul_zero] at hc
      exact hg0 hc.symm
    obtain ⟨M, hMm⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K y) n m)
    obtain ⟨a, -, hv3⟩ := hvg.2
    obtain ⟨w, -, hwi, hfw⟩ := hv3 M hMm
    rw [locAt_onor_eq_toE_of_isEmpty hpt n hm M hMm] at hwi
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hfw
    have hinv : (((fπ⁻¹ : K)) : E) ∈ Statement.mapToExtension K y := by
      rw [IntermediateField.coe_inv, hfw]; exact hwi
    obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.mp hinv
    have hc' : c = fπ⁻¹ := Subtype.ext hce
    rw [hfπ]
    refine Submodule.mem_span_singleton.mpr ⟨⟨fπ⁻¹, hc' ▸ hc⟩, ?_⟩
    rw [Subalgebra.smul_def]
    exact inv_mul_cancel₀ hfπ0
  · refine ⟨fun R _ i => i.elim0, ?_, ?_, fun i => i.elim0⟩
    · intro R hR M hM
      have hpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hWv hR.1
      obtain ⟨hRX, h1π⟩ := mem_base_of_offCentre hX hπ hMod hR.1 hR.2
      have hG := hGG R hRX h1π
      have hO := locAt_onor_eq_toE_of_isEmpty hpt n hm M hM
      haveI := hreg R hRX
      have hregT : IsRegularLocalRing (Statement.mapToExtension K R) :=
        IsRegularLocalRing.of_ringEquiv (Subalgebra.equivMapOfInjective R K.val Subtype.val_injective).toRingEquiv
      exact normalisationGood_of_isEmpty _ n (hO.symm ▸ hregT) (hO.symm ▸ hG)
    · intro R hR M hM
      exact ⟨fun ⟨i, _⟩ => i.elim0, fun h => absurd hR.2 h⟩

theorem adaptedNeighbourhoodExists_of_exists (h : FoliationSetting K F X π → ∀ P : StrongVGPoint K F X π, ∃ V, IsAdaptedNbhd P V) :
    AdaptedNbhdExists K F X π :=
  fun hS P => ⟨h hS P, adaptedNbhd_offCentre_of_isEmpty K F X π hS P⟩

end Foliation.AllRanks.Global.EtaleSpreading
