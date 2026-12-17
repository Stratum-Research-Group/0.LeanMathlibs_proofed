import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FractionSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

theorem quotientOfHomogeneousChartIsChart_of_normalizationFinite (hB : ChartAxioms k) (hG : GradingProperties k) (hK : KrullDomainProperty k) (hnf : NormalizationFinite k) : QuotientOfHomogeneousChartIsChart k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H B u du hBc hBi hu hdu hpos
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have hW : FractionSubalgebraValuation.WeightZeroInBase (K := K) F'.G := fun l x hx hl => torsorWeightZeroMemRange k K K' j F W V' Nn Dd r T F' Jp H l x hx hl
  obtain ⟨hT, -, -, -, -, hKm, hTw, -⟩ := H.2.2.2.2.2.2.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, du (Fin.last j) = n := ⟨(du (Fin.last j)).toNat, by omega⟩
  have hn0 : 0 < n := by omega
  have hT0 := RadiusTorsor.ne_zero_of_transcendental hT
  have hut : Transcendental K u := by
    have hy : u * (T ^ n)⁻¹ ∈ F'.G.pc (du + -(n • (Fin.snoc 0 1 : Fin (j + 1) → ℤ))) :=
      F'.G.mul _ _ _ _ hdu (F'.G.inv _ _ (TorsorBlowupDescent.pow_mem_piece F'.G hTw n))
    obtain ⟨c, hc⟩ := hW _ _ hy (by simp [hn, Fin.snoc_last])
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact mul_ne_zero hu.2.1 (inv_ne_zero (pow_ne_zero n hT0)) hc
    have hue : u = radiusTorsorUnit (1 : K) c n T := by
      unfold radiusTorsorUnit
      rw [div_one, ← hc]
      field_simp
    rw [hue]
    exact RadiusTorsor.transcendental_radiusTorsorUnit one_ne_zero hc0 hn0 hT
  obtain ⟨Tg, hTgf, hBeq, hgen⟩ := FractionSubalgebraValuation.exists_generators_pow_eq_algebraMap_mul_pow hG hW hBc hBi hu hdu hn
  choose! cf ef hcfB hcf using hgen
  obtain ⟨R, hRV⟩ := H.2.2.1
  obtain ⟨A, m1, m2, hRadiusTorsorChartData, -⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hB hG K j F W V' Nn Dd r (FractionSubalgebraValuation.radiusTorsorHypotheses_of_torsorDescentHypotheses H) R hRV
  have hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A := hRadiusTorsorChartData.1
  obtain ⟨S, hSf, hS⟩ := Subalgebra.fg_def.1 hA.1
  have hfrac := FractionSubalgebraValuation.mem_fractionSubalgebra_comapBase hB hG F.G hW hKm hBc hBi hu hdu hn hn0
  have hgs : ∀ s ∈ S, ∃ p q : K, p ∈ comapBase (K := K) B ∧ q ∈ comapBase (K := K) B ∧ q ≠ 0 ∧ s = p / q :=
    fun s _ => by
      obtain ⟨a, ha, b, hb, hb0, e⟩ := hfrac s
      exact ⟨a, b, ha, hb, hb0, e⟩
  choose! pf qf hpf hqf hqf0 hpq using hgs
  set C : Subalgebra k K := Algebra.adjoin k (cf '' Tg ∪ pf '' S ∪ qf '' S) with hCdef
  have hCfg : C.FG :=
    Subalgebra.fg_def.2 ⟨_, ((hTgf.image cf).union (hSf.image pf)).union (hSf.image qf), rfl⟩
  have hcC : ∀ g ∈ Tg, cf g ∈ C := fun g hg => Algebra.subset_adjoin (Or.inl (Or.inl ⟨g, hg, rfl⟩))
  have hCB0 : C ≤ comapBase (K := K) B := by
    apply Algebra.adjoin_le
    rintro x ((⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact hcfB g hg
    · exact hpf s hs
    · exact hqf s hs
  have hAfrac : A ≤ FractionSubalgebraValuation.fractionSubalgebra C := by
    rw [← hS]
    apply Algebra.adjoin_le
    intro s hs
    exact ⟨pf s, Algebra.subset_adjoin (Or.inl (Or.inr ⟨s, hs, rfl⟩)), qf s,
      Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩), hqf0 s hs, hpq s hs⟩
  have hCfrac : IsFractionField C := by
    intro x
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 x
    obtain ⟨a', ha', b', hb', hb0', e⟩ := FractionSubalgebraValuation.div_mem_fractionSubalgebra (hAfrac ha) (hAfrac hb)
    exact ⟨a', ha', b', hb', hb0', e⟩
  have hBO : ∀ O : Subalgebra k K, IsValuationSubalgebra O → (∀ g ∈ Tg, cf g ∈ O) →
      ∃ O' : Subalgebra k K', IsValuationSubalgebra O' ∧ comapBase (K := K) O' = O ∧ B ≤ O' := by
    intro O hO hcO
    obtain ⟨O', hO', hdown, hu1, hu2⟩ := FractionSubalgebraValuation.exists_isValuationSubalgebra_extension_isUnit hB hO hut
    refine ⟨O', hO', hdown, FractionSubalgebraValuation.adjoin_le_isValuationSubalgebra_of_pow_eq hB hBeq hn0 hcf hO' hu1 hu2 fun g hg => ?_⟩
    show cf g ∈ comapBase (K := K) O'
    rw [hdown]
    exact hcO g hg
  have hB0eq : comapBase (K := K) B = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C := by
    apply le_antisymm
    · intro y hy
      apply (ToricExtensionNormalizedBlowup.mem_normalization_iff hB).2
      intro O hO hCO
      obtain ⟨O', -, hdown, hBO'⟩ := hBO O hO (fun g hg => hCO (hcC g hg))
      rw [← hdown]
      exact hBO' hy
    · exact RadiusTorsor.normalization_le_of_le hCB0 (TorsorBlowupDescent.isNormal_comapBase hBc.2.2)
  have hB0c : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (comapBase (K := K) B) := by
    rw [hB0eq]
    exact (hnf hCfg hCfrac).1
  have hlauB : LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u ≤ B := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.mapToExtensionField_le_of_le_comapBase le_rfl hx
    · rcases hx with rfl | hx
      · exact hu.1
      · rw [Set.mem_singleton_iff.1 hx]
        exact hu.2.2
  have hBlau : B = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u) := by
    apply le_antisymm
    · have h1 : Algebra.adjoin k Tg ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u) := by
        apply Algebra.adjoin_le
        intro g hg
        apply Algebra.subset_adjoin
        refine FractionSubalgebraValuation.isIntegral_of_pow_mem hn0 (mul_mem ?_ (TorsorBlowupDescent.zpow_mem_of_inv_mem (LaurentAdjoin.mem_laurentAdjoin_self _ u)
          (LaurentAdjoin.inv_mem_laurentAdjoin _ u) _)) (hcf g hg)
        exact Algebra.subset_adjoin (Or.inl ⟨cf g, hcfB g hg, rfl⟩)
      calc B = Algebra.adjoin k Tg := hBeq
        _ ≤ _ := h1
    · exact RadiusTorsor.normalization_le_of_le hlauB hBc.2.2
  have htr : ∀ R' ∈ spec B, comapBase (K := K) R' ∈ spec (comapBase (K := K) B) := by
    intro R' hR'
    have hR'' : R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u)) := by
      rw [← hBlau]
      exact hR'
    exact LaurentAdjoin.comapBase_mem_spec_of_mem_spec_normalization hB hK hB0c hut hR''
  refine ⟨hB0c, ?_⟩
  ext R0
  constructor
  · rintro ⟨R', hR', rfl⟩
    exact htr R' hR'
  · intro hR0
    have hloc : IsLocalSubalgebra R0 := (hB.spec_iff.1 hR0).1
    obtain ⟨O, hO, hOR0⟩ := hB.val_ex hloc
    have hB0O : comapBase (K := K) B ≤ O := (TorsorBlowupDescent.le_of_mem_spec hB hR0).trans hOR0.1
    obtain ⟨O', hO', hdown, hBO'⟩ := hBO O hO (fun g hg => hB0O (hcfB g hg))
    obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre (hB.val hO').1 hBO'
    have hd := TorsorBlowupDescent.dominates_comapBase (K := K) hdom
    rw [hdown] at hd
    obtain ⟨Rc, -, huniq⟩ := hB.centre (hB.val hO).1 hB0O
    exact ⟨R', hR', (huniq _ ⟨htr R' hR', hd⟩).trans (huniq _ ⟨hR0, hOR0⟩).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
