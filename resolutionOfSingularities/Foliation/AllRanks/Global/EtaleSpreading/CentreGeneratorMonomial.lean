import Foliation.AllRanks.Global.EtaleSpreading.DataZeroIsPrimeDivisor
import Foliation.Curves.GlobalStep.PreGoodBlowupFromValuations
import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {f g : K} (hg0 : g ≠ 0)
    (h : spanIn R {f} = spanIn R {g}) : IsUnitIn R (f / g) := by
  have hf : f ∈ spanIn R {g} := by rw [← h]; exact Submodule.subset_span (Set.mem_singleton f)
  have hg : g ∈ spanIn R {f} := by rw [h]; exact Submodule.subset_span (Set.mem_singleton g)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hg
  rw [Subalgebra.smul_def, smul_eq_mul] at hc hd
  have hf0 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hd; exact hg0 hd.symm
  refine ⟨?_, div_ne_zero hf0 hg0, ?_⟩
  · rw [← hc, mul_div_cancel_right₀ _ hg0]; exact c.2
  · rw [inv_div, ← hd, mul_div_cancel_right₀ _ hf0]; exact d.2

theorem centreGenerator_ne_zero (P : StrongVGPoint K F X π) {R : Subalgebra k K} (hR : R ∈ P.model) {f : K}
    (hf : pullback X π R = spanIn R {f}) : f ≠ 0 := by
  rintro rfl
  obtain ⟨J, -, -, -, hprinc⟩ := P.isNormalizedBlowupModel
  obtain ⟨g, hg0, hg⟩ := hprinc R hR
  have hgm : g ∈ spanIn R {g} := Submodule.subset_span (Set.mem_singleton g)
  rw [← hg, hf] at hgm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgm
  rw [smul_zero] at hc
  exact hg0 hc.symm

variable (K F X π)

theorem centreGenerator_eq_unit_mul_monomial : GeneratorIsUnitTimesRootMonomial K F X π := by
  intro hS P V hV
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hOv : LiesOver P.model X := over_of_isNormalizedBlowupModel hX P.isNormalizedBlowupModel
  have h5 := adaptedNeighbourhood_centreStructure K F X π hS P V hV
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, ((P.equations i : K) : E) = P.roots i ^ P.rootDegree := fun i => (P.isStronglyVeryGood_roots.1.1.2.2.1 i).symm
  have hpt : ∀ R ∈ V, IsPoint R := fun R hR => Seeing.isPoint_of_mem_isVariety P.isNormalVariety (hV.1.1 hR)
  have hloc : ∀ R ∈ V, IsLocalSubalgebra R := fun R hR => Seeing.isLocalSubalgebra_of_mem_isVariety P.isNormalVariety (hV.1.1 hR)
  have hdom : ∀ R ∈ V, ∃ R₁ ∈ X, Dominates R R₁ := fun R hR => hOv R (hV.1.1 hR)
  obtain ⟨-, a, ha, hv3⟩ := P.isStronglyVeryGood_roots
  refine ⟨a, ha, ?_⟩
  have hn0 : ∀ i, P.roots i ≠ 0 := vgPoint_root_ne_zero P
  have hN0 : (∏ i, P.roots i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hn0 i))
  have hGpE : (((∏ i, P.equations i ^ a i : K)) : E) = (∏ i, P.roots i ^ a i) ^ P.rootDegree := by
    push_cast
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => by rw [hGn i]; ring)
  have hGp0 : (∏ i, P.equations i ^ a i : K) ≠ 0 := by
    intro h0
    have : (((∏ i, P.equations i ^ a i : K)) : E) = 0 := by rw [h0]; rfl
    rw [hGpE] at this
    exact hN0 (pow_eq_zero_iff hm.ne' |>.mp this)
  have hfπ0 : P.fπ ≠ 0 := centreGenerator_ne_zero P P.point_mem P.hfπ

  have hyU : IsUnitIn P.point (P.fπ ^ P.rootDegree / ∏ i, P.equations i ^ a i) := by
    have hgy : ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree), M.IsMaximal →
        ((P.fπ : E) / ∏ i, P.roots i ^ a i) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree) M ∧
        ((P.fπ : E) / ∏ i, P.roots i ^ a i)⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree) M := by
      intro M hM
      obtain ⟨w, hw, hwi, hfw⟩ := hv3 M hM
      have e : (P.fπ : E) / ∏ i, P.roots i ^ a i = w := by rw [hfw]; field_simp
      rw [e]; exact ⟨hw, hwi⟩
    have h1 := mem_of_forall_maximal_mem_localisation _ (fun M hM => (hgy M hM).1)
    have h2 := mem_of_forall_maximal_mem_localisation _ (fun M hM => (hgy M hM).2)
    have e1 : (((P.fπ ^ P.rootDegree / ∏ i, P.equations i ^ a i : K)) : E) = ((P.fπ : E) / ∏ i, P.roots i ^ a i) ^ P.rootDegree := by
      rw [div_pow, ← hGpE]; push_cast; rfl
    have e2 : ((((P.fπ ^ P.rootDegree / ∏ i, P.equations i ^ a i)⁻¹ : K)) : E) = (((P.fπ : E) / ∏ i, P.roots i ^ a i)⁻¹) ^ P.rootDegree := by
      rw [IntermediateField.coe_inv, e1, inv_pow]
    refine ⟨mem_of_isIntegral_toE (hpt P.point hV.2.1) ?_, div_ne_zero (pow_ne_zero _ hfπ0) hGp0,
      mem_of_isIntegral_toE (hpt P.point hV.2.1) ?_⟩
    · rw [e1]; exact (Subalgebra.pow_mem _ h1 _).1
    · rw [e2]; exact (Subalgebra.pow_mem _ h2 _).1

  have hRU : ∀ R ∈ V, ∀ f : K, pullback X π R = spanIn R {f} → IsUnitIn R (f ^ P.rootDegree / ∏ i, P.equations i ^ a i) := by
    intro R hR f hf
    have hf0 : f ≠ 0 := centreGenerator_ne_zero P (hV.1.1 hR) hf
    have key : ∀ E' : Subalgebra k K, IsPrimeDivisorPoint P.model E' → R ≤ E' → IsUnitIn E' (f ^ P.rootDegree / ∏ i, P.equations i ^ a i) := by
      intro E' hE' hRE'
      obtain ⟨A, -, hRA, hAV⟩ := hV.1.2 R hR
      have hAR : A ≤ R := by
        obtain ⟨p, -, rfl⟩ := hRA
        exact fun a ha => Algebra.subset_adjoin (Or.inl ha)
      have hE'A : E' ∈ spec A :=
        (ChartProperties.normalVarietyProperties k).chart_mem P.isNormalVariety (fun x hx => hV.1.1 (hAV hx)) hE'.1 (le_trans hAR hRE')
      have hE'V : E' ∈ V := hAV hE'A
      have hpE : pullback X π E' = spanIn E' {f} := by
        rw [pull_eq_spanIn_pull_of_le hX hπ (hloc R hR) (hloc E' hE'V) (hdom R hR) (hdom E' hE'V) hRE', hf,
          Seeing.spanIn_spanIn_of_le hRE']
      by_cases hZ : (1 : K) ∈ pullback X π E'
      · have hfU : IsUnitIn E' f := by
          rw [hpE] at hZ
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hZ
          rw [Subalgebra.smul_def, smul_eq_mul] at hc
          refine ⟨?_, hf0, ?_⟩
          · have hfE : f ∈ E' := by
              have := pull_subset_of_dominates' hX hπ (hdom E' hE'V).choose_spec.1 (hloc E' hE'V)
                (hdom E' hE'V).choose_spec.2 (show f ∈ pullback X π E' by
                  rw [hpE]; exact Submodule.subset_span (Set.mem_singleton f))
              exact this
            exact hfE
          · have : f⁻¹ = c := by rw [← one_div, ← hc]; field_simp
            rw [this]; exact c.2
        have hGU : ∀ i, IsUnitIn E' (P.equations i) := by
          intro i
          refine isUnitIn_of_mem_of_not_nonUnits ((h5.2 i).1 E' hE'V) (fun hnu => ?_)
          exact ((h5.1 E' hE'V).2 ⟨i, hnu⟩) hZ
        exact LocalGoodness.isUnitIn_div (LocalGoodness.isUnitIn_pow hfU _) (LocalGoodness.isUnitIn_prod _ (fun i _ => LocalGoodness.isUnitIn_pow (hGU i) _))
      · obtain ⟨i, hi⟩ := (h5.1 E' hE'V).1 hZ
        obtain ⟨Pi, hPiV, hPi1, hyPi, hiff⟩ := (h5.2 i).2
        have hEP : E' = Pi :=
          eq_of_le_of_ringKrullDim_eq_one P.isNormalVariety hE'.1 (hV.1.1 hPiV) ((hiff E' hE'V).1 hi) hE'.2 hPi1
        subst hEP
        have hpE' : pullback X π E' = spanIn E' {P.fπ} := by
          rw [pull_eq_spanIn_pull_of_le hX hπ (hloc P.point hV.2.1) (hloc E' hE'V) (hdom P.point hV.2.1) (hdom E' hE'V) hyPi,
            P.hfπ, Seeing.spanIn_spanIn_of_le hyPi]
        have hq : IsUnitIn E' (f / P.fπ) := isUnitIn_div_of_spanIn_eq hfπ0 (hpE.symm.trans hpE')
        have e : f ^ P.rootDegree / ∏ i, P.equations i ^ a i = (f / P.fπ) ^ P.rootDegree * (P.fπ ^ P.rootDegree / ∏ i, P.equations i ^ a i) := by
          rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hfπ0)]
        rw [e]
        exact isUnitIn_mul (LocalGoodness.isUnitIn_pow hq _) (isUnitIn_mono hyPi hyU)
    have hmemR : ∀ x : K, (∀ E', IsPrimeDivisorPoint P.model E' → R ≤ E' → x ∈ E') → x ∈ R := by
      intro x hx
      exact memOfNonnegAtPrimeDivisors k K P.model P.isNormalVariety R (hV.1.1 hR) x (fun E' hE' hRE' ν hν => by
        have : x ∈ {f : K | 0 ≤ ν f} := by rw [hν.1]; exact hx E' hE' hRE'
        exact this)
    exact ⟨hmemR _ (fun E' h1 h2 => (key E' h1 h2).1), div_ne_zero (pow_ne_zero _ hf0) hGp0,
      hmemR _ (fun E' h1 h2 => (key E' h1 h2).2.2)⟩

  intro R hR f hf M hM
  have hU := hRU R hR f hf
  have hkp : ∀ z : E, z ∈ K → z ∈ kummerExtension K P.roots P.rootDegree := fun z hz => Local.Uniformization.mem_kprime_of_mem K P.roots P.rootDegree hz
  have hnK : ∀ i, P.roots i ∈ kummerExtension K P.roots P.rootDegree := fun i =>
    (IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩) : P.roots i ∈ IntermediateField.adjoin K _)
  have hNK : (∏ i, P.roots i ^ a i) ∈ kummerExtension K P.roots P.rootDegree :=
    prod_mem (fun i _ => pow_mem (hnK i) _)
  have hgK : (f : E) / ∏ i, P.roots i ^ a i ∈ kummerExtension K P.roots P.rootDegree := div_mem (hkp _ f.2) hNK
  have e1 : (((f ^ P.rootDegree / ∏ i, P.equations i ^ a i : K)) : E) = ((f : E) / ∏ i, P.roots i ^ a i) ^ P.rootDegree := by
    rw [div_pow, ← hGpE]; push_cast; rfl
  have e2 : ((((f ^ P.rootDegree / ∏ i, P.equations i ^ a i)⁻¹ : K)) : E) = (((f : E) / ∏ i, P.roots i ^ a i)⁻¹) ^ P.rootDegree := by
    rw [IntermediateField.coe_inv, e1, inv_pow]
  have hint : ∀ z : E, z ^ P.rootDegree ∈ Statement.mapToExtension K R → IsIntegral (Statement.mapToExtension K R) z := fun z hz =>
    IsIntegral.of_pow hm (by
      have := isIntegral_algebraMap (R := Statement.mapToExtension K R) (A := E) (x := (⟨z ^ P.rootDegree, hz⟩ : Statement.mapToExtension K R))
      simpa using this)
  have hgO : (f : E) / ∏ i, P.roots i ^ a i ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree :=
    ⟨hint _ (by rw [← e1]; exact Subalgebra.mem_map.mpr ⟨_, hU.1, rfl⟩), hgK⟩
  have hgO' : ((f : E) / ∏ i, P.roots i ^ a i)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree :=
    ⟨hint _ (by rw [← e2]; exact Subalgebra.mem_map.mpr ⟨_, hU.2.2, rfl⟩), (kummerExtension K P.roots P.rootDegree).inv_mem hgK⟩
  refine ⟨(f : E) / ∏ i, P.roots i ^ a i, le_locAt_maximal _ hM hgO, le_locAt_maximal _ hM hgO', ?_⟩
  field_simp

end Foliation.AllRanks.Global.EtaleSpreading
