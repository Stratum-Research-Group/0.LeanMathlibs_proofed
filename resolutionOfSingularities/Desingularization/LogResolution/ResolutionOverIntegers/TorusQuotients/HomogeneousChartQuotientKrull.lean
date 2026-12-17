import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousChartQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (k : Type u) [CommRing k]

theorem quotientOfHomogeneousChartIsHomogeneousChart_of_krullDomainProperty (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hK : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.KrullDomainProperty k)
    (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) : LogBlowupUnitLocus.QuotientOfHomogeneousChartIsHomogeneousChart k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ j G G' T hT hadj hKm hTw B u du hBc hBi hu hdu hpos
  have hW : FractionSubalgebraValuation.WeightZeroInBase (K := K) G' := weightZeroInBase_of_adjoin_transcendental G G' hT hadj hKm hTw
  obtain ⟨n, hn⟩ : ∃ n : ℕ, du (Fin.last j) = n := ⟨(du (Fin.last j)).toNat, by omega⟩
  have hn0 : 0 < n := by omega
  have hT0 := RadiusTorsor.ne_zero_of_transcendental hT
  have hut : Transcendental K u := by
    have hy : u * (T ^ n)⁻¹ ∈ G'.pc (du + -(n • (Fin.snoc 0 1 : Fin (j + 1) → ℤ))) :=
      G'.mul _ _ _ _ hdu (G'.inv _ _ (TorsorBlowupDescent.pow_mem_piece G' hTw n))
    obtain ⟨c, hc⟩ := hW _ _ hy (by simp [hn, Fin.snoc_last])
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc
      exact mul_ne_zero hu.2.1 (inv_ne_zero (pow_ne_zero n hT0)) hc
    have hue : u = radiusTorsorUnit (1 : K) c n T := by
      unfold radiusTorsorUnit; rw [div_one, ← hc]; field_simp
    rw [hue]; exact RadiusTorsor.transcendental_radiusTorsorUnit one_ne_zero hc0 hn0 hT
  obtain ⟨Tg, hTgf, hhomTg, hBeq⟩ := hG.gens hBi hBc.1
  have hgen : ∀ g ∈ Tg, ∃ c : K, ∃ e : ℤ, algebraMap K K' c ∈ B ∧ g ^ n = algebraMap K K' c * u ^ e := by
    intro g hg
    obtain ⟨l, hl⟩ := hhomTg g hg
    have hy : g ^ n * u ^ (-(l (Fin.last j))) ∈ G'.pc (n • l + (-(l (Fin.last j))) • du) :=
      G'.mul _ _ _ _ (TorsorBlowupDescent.pow_mem_piece G' hl n) (TorsorBlowupDescent.zpow_mem_piece G' hdu _)
    obtain ⟨c, hc⟩ := hW _ _ hy (by simp [hn]; ring)
    have hgB : g ∈ B := by rw [hBeq]; exact Algebra.subset_adjoin hg
    refine ⟨c, l (Fin.last j), ?_, ?_⟩
    · rw [← hc]; exact mul_mem (pow_mem hgB n) (TorsorBlowupDescent.zpow_mem_of_inv_mem hu.1 hu.2.2 _)
    · rw [← hc, mul_assoc, ← zpow_add₀ hu.2.1]; simp
  choose! cf ef hcfB hcf using hgen
  have hgh : ∀ g ∈ Tg, ∃ h : K, ∃ e : ℤ, g = algebraMap K K' h * T ^ e := by
    intro g hg
    obtain ⟨l, hl⟩ := hhomTg g hg
    have hy : g * T ^ (-(l (Fin.last j))) ∈ G'.pc (l + (-(l (Fin.last j))) • (Fin.snoc 0 1 : Fin (j + 1) → ℤ)) :=
      G'.mul _ _ _ _ hl (TorsorBlowupDescent.zpow_mem_piece G' hTw _)
    obtain ⟨h, hh⟩ := hW _ _ hy (by simp [Fin.snoc_last])
    refine ⟨h, l (Fin.last j), ?_⟩
    rw [← hh, mul_assoc, ← zpow_add₀ hT0]; simp
  choose! hf eg hhf using hgh
  have hfrac := FractionSubalgebraValuation.mem_fractionSubalgebra_comapBase hB hG G hW hKm hBc hBi hu hdu hn hn0
  have hgs : ∀ g ∈ Tg, ∃ p q : K, p ∈ comapBase (K := K) B ∧ q ∈ comapBase (K := K) B ∧ q ≠ 0 ∧ hf g = p / q :=
    fun g _ => by obtain ⟨a, ha, b, hb, hb0, e⟩ := hfrac (hf g); exact ⟨a, b, ha, hb, hb0, e⟩
  choose! pf qf hpf hqf hqf0 hpq using hgs
  set C : Subalgebra k K := Algebra.adjoin k (cf '' Tg ∪ pf '' Tg ∪ qf '' Tg) with hCdef
  have hCfg : C.FG := Subalgebra.fg_def.2 ⟨_, ((hTgf.image cf).union (hTgf.image pf)).union (hTgf.image qf), rfl⟩
  have hcC : ∀ g ∈ Tg, cf g ∈ C := fun g hg => Algebra.subset_adjoin (Or.inl (Or.inl ⟨g, hg, rfl⟩))
  have hCB0 : C ≤ comapBase (K := K) B := by
    apply Algebra.adjoin_le
    rintro x ((⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact hcfB g hg
    · exact hpf g hg
    · exact hqf g hg
  set D : Subalgebra k K' := Algebra.adjoin k ((algebraMap K K') '' (C : Set K) ∪ {T}) with hDdef
  have hDE : ∀ z ∈ D, z ∈ FractionSubalgebraValuation.fractionSubalgebra D := fun z hz => ⟨z, hz, 1, one_mem _, one_ne_zero, (div_one z).symm⟩
  have hCD : ∀ c ∈ C, algebraMap K K' c ∈ FractionSubalgebraValuation.fractionSubalgebra D :=
    fun c hc => hDE _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩))
  have hTMemFraction : T ∈ FractionSubalgebraValuation.fractionSubalgebra D := hDE _ (Algebra.subset_adjoin (Or.inr rfl))
  have hTiE : T⁻¹ ∈ FractionSubalgebraValuation.fractionSubalgebra D := by
    have := FractionSubalgebraValuation.div_mem_fractionSubalgebra (one_mem (FractionSubalgebraValuation.fractionSubalgebra D)) hTMemFraction; rwa [one_div] at this
  have hBE : B ≤ FractionSubalgebraValuation.fractionSubalgebra D := by
    rw [hBeq]; apply Algebra.adjoin_le; intro g hg
    rw [hhf g hg, hpq g hg, map_div₀]
    refine mul_mem (FractionSubalgebraValuation.div_mem_fractionSubalgebra (hCD _ ?_) (hCD _ ?_)) (TorsorBlowupDescent.zpow_mem_of_inv_mem hTMemFraction hTiE _)
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
  have hCfrac : IsFractionField C := by
    intro x
    obtain ⟨a, ha, b, hb, -, hab⟩ := hBc.2.1 (algebraMap K K' x)
    have hxE : algebraMap K K' x ∈ FractionSubalgebraValuation.fractionSubalgebra D := hab ▸ FractionSubalgebraValuation.div_mem_fractionSubalgebra (hBE ha) (hBE hb)
    obtain ⟨a', ha', b', hb', hb0', e⟩ := hxE
    obtain ⟨p, rfl⟩ := exists_evalAt_eq_of_mem_adjoin C T ha'
    obtain ⟨q, rfl⟩ := exists_evalAt_eq_of_mem_adjoin C T hb'
    exact mem_fractionSubalgebra_of_evalAt_div C hT p q hb0' e
  have hBO : ∀ O : Subalgebra k K, IsValuationSubalgebra O → (∀ g ∈ Tg, cf g ∈ O) →
      ∃ O' : Subalgebra k K', IsValuationSubalgebra O' ∧ comapBase (K := K) O' = O ∧ B ≤ O' := by
    intro O hO hcO
    obtain ⟨O', hO', hdown, hu1, hu2⟩ := FractionSubalgebraValuation.exists_isValuationSubalgebra_extension_isUnit hB hO hut
    refine ⟨O', hO', hdown, FractionSubalgebraValuation.adjoin_le_isValuationSubalgebra_of_pow_eq hB hBeq hn0 hcf hO' hu1 hu2 fun g hg => ?_⟩
    show cf g ∈ comapBase (K := K) O'
    rw [hdown]; exact hcO g hg
  have hB0eq : comapBase (K := K) B = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C := by
    apply le_antisymm
    · intro y hy
      apply (ToricExtensionNormalizedBlowup.mem_normalization_iff hB).2
      intro O hO hCO
      obtain ⟨O', -, hdown, hBO'⟩ := hBO O hO (fun g hg => hCO (hcC g hg))
      rw [← hdown]; exact hBO' hy
    · exact RadiusTorsor.normalization_le_of_le hCB0 (TorsorBlowupDescent.isNormal_comapBase hBc.2.2)
  have hB0c : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (comapBase (K := K) B) := by rw [hB0eq]; exact (hnf hCfg hCfrac).1
  have hlauB : LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u ≤ B := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.mapToExtensionField_le_of_le_comapBase le_rfl hx
    · rcases hx with rfl | hx
      · exact hu.1
      · rw [Set.mem_singleton_iff.1 hx]; exact hu.2.2
  have hBlau : B = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u) := by
    apply le_antisymm
    · have h1 : Algebra.adjoin k Tg ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (LaurentAdjoin.laurentAdjoin (comapBase (K := K) B) u) := by
        apply Algebra.adjoin_le; intro g hg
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
      rw [← hBlau]; exact hR'
    exact LaurentAdjoin.comapBase_mem_spec_of_mem_spec_normalization hB hK hB0c hut hR''
  refine ⟨hB0c, WeightIdealProductDescent.isHomogeneous_comapBase hG G G' hKm hW hBi, ?_⟩
  ext R0
  constructor
  · rintro ⟨R', hR', rfl⟩; exact htr R' hR'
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

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HomogeneousChartQuotient
