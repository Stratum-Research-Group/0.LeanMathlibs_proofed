import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroRootGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise
universe u

variable (k : Type u) [CommRing k]

theorem weightZeroIdealLocallyHomogeneouslyGenerated_of_gradingProperties (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k)
    (hI : IdealSheafProperties k) (hM : ModelProperties k) (hTr : RadiusTorsorRestrictMemSpecOfMemChart k) : WeightZeroIdealLocallyHomogeneouslyGenerated k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H R hR
  obtain ⟨hW, hV', hne, hinv, hr, ht, htors, hJ⟩ := H
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' Nn Dd r := ⟨hW, hV', hne, hinv, hr, ht⟩
  obtain ⟨hTt, hTa, hX, -, -, hup, hTd, hU⟩ := htors
  have hWv : IsNormalVariety W := (hM.var hW).1
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hb hgr K j F W V' Nn Dd r hH R hR
  obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1
  have hBc : IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) := RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTa
  have hBi : F'.G.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := ExtendedGrading.isHomogeneous_radiusTorsorChart hgr hni hD h₁ h₂ hr hq hTa hup hTd
  have hBX : spec (radiusTorsorChart A m₁ m₂ r T) ⊆ F'.X := by
    rw [hX]; exact fun R hR => ⟨A, m₁, m₂, hD, hR⟩
  obtain ⟨S, -, ⟨hSB, hgen⟩, hhom, hS0, hSne⟩ := hI.inv_fin hJ.1 hJ.2.1 hBc hBi hBX
  have hAB : ∀ a ∈ A, algebraMap K K' a ∈ radiusTorsorChart A m₁ m₂ r T :=
    fun a ha => RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩
  have hPB : S ^ r ⊆ radiusTorsorChart A m₁ m₂ r T := ExtendedGrading.pow_subset_of_subset hSB r
  have hPh : ∀ p ∈ S ^ r, IsHomogeneous F'.G p := ExtendedGrading.isHomogeneous_of_mem_pow hhom r
  have hpow : ∀ R'' ∈ spec (radiusTorsorChart A m₁ m₂ r T), idealPow Jp r R'' = spanIn R'' (S ^ r) :=
    fun R'' h => ExtendedGrading.idealPow_eq_spanIn_pow (hgen R'' h) r
  have hIA : ∀ f : K, algebraMap K K' f ∈ spanIn (radiusTorsorChart A m₁ m₂ r T) (S ^ r) → f ∈ A := fun f hf =>
    (RadiusTorsor.algebraMap_mem_radiusTorsorChart_iff hD.1 h₁ h₂ hr hTt f).1 (mem_of_mem_span_of_subset hPB _ hf)
  set H0 : Set K := {f | algebraMap K K' f ∈ spanIn (radiusTorsorChart A m₁ m₂ r T) (S ^ r) ∧ IsHomogeneous F.G f} with hH0
  have hH0A : H0 ⊆ A := fun f hf => hIA f hf.1
  have hdec : ∀ f : K, algebraMap K K' f ∈ spanIn (radiusTorsorChart A m₁ m₂ r T) (S ^ r) → f ∈ spanIn A H0 := by
    classical
    intro f hf
    obtain ⟨s, c, hc, rfl⟩ := hgr.decomp hD.2.1 (hIA f hf)
    let c' : (Fin (j + 1) → ℤ) → K' := fun m => if m (Fin.last j) = 0 then algebraMap K K' (c (Fin.init m)) else 0
    have hc'w : ∀ m, c' m ∈ F'.G.pc m := by
      intro m
      by_cases hm : m (Fin.last j) = 0
      · have e : (Fin.snoc (Fin.init m) 0 : Fin (j + 1) → ℤ) = m := by rw [← hm]; exact Fin.snoc_init_self m
        have := hup _ _ (hc (Fin.init m)).1
        rw [e] at this
        simpa only [c', hm, if_true] using this
      · simp only [c', hm, if_false]; exact Submodule.zero_mem _
    have hsum : ∑ m ∈ s.image (fun l => (Fin.snoc l 0 : Fin (j + 1) → ℤ)), c' m = algebraMap K K' (∑ l ∈ s, c l) := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg Fin.init h), map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [c', Fin.snoc_last, Fin.init_snoc]
    have hcomp := hgr.comp (s.image (fun l => (Fin.snoc l 0 : Fin (j + 1) → ℤ))) c' hBi hPh hc'w (by rw [hsum]; exact hf)
    show _ ∈ Submodule.span A H0
    refine Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨?_, ⟨l, (hc l).1⟩⟩
    have := hcomp (Fin.snoc l 0) (Finset.mem_image_of_mem _ hl)
    simpa [c', Fin.snoc_last, Fin.init_snoc] using this
  obtain ⟨Tg, hTgH, hTgf, hTgspan⟩ := hb.fin_span (hb.chart hD.1).1 hH0A
  have honB : ∀ R₀ ∈ spec A, ∀ R'' ∈ F'.X, R₀ ≤ comapBase (K := K) R'' → R'' ∈ spec (radiusTorsorChart A m₁ m₂ r T) := by
    intro R₀ hR₀ R'' hR'' hle
    have hR''t : R'' ∈ radiusTorsorOfIdeals F.G V' Nn Dd r T := hX ▸ hR''
    obtain ⟨baseChart, n₁, n₂, hD0, hR''B⟩ := hR''t
    have hdW : comapBase (K := K) R'' ∈ W :=
      hV'.1 (hD0.2.2.1 (hTr K j F W V' Nn Dd r hH K' T hTt hTa R'' (hX ▸ hR'') baseChart n₁ n₂ hD0 hR''B))
    have hdA : comapBase (K := K) R'' ∈ spec A :=
      hv.chart_mem hWv (hD.2.2.1.trans hV'.1) hdW ((RadiusTorsor.le_of_mem_spec hR₀).trans hle)
    exact LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH hTt hTa hD0 hD hR''B hdA
  refine ⟨A, Tg, hD.1, hD.2.1, hRA, hD.2.2.1, hTgf, ⟨hTgH.trans hH0A, fun R₀ hR₀ => ?_⟩,
    fun f hf => (hTgH hf).2, ?_⟩
  · have hR₀A : A ≤ R₀ := RadiusTorsor.le_of_mem_spec hR₀
    ext f
    constructor
    · intro hf
      have hU1 : (1 : K') ∈ algebraMap K K' '' {a | a ∈ A ∧ IsUnitIn R₀ a} :=
        ⟨1, ⟨A.one_mem, R₀.one_mem, one_ne_zero, by rw [inv_one]; exact R₀.one_mem⟩, map_one _⟩
      have hUm : ∀ a ∈ algebraMap K K' '' {a | a ∈ A ∧ IsUnitIn R₀ a}, ∀ b ∈ algebraMap K K' '' {a | a ∈ A ∧ IsUnitIn R₀ a},
          a * b ∈ algebraMap K K' '' {a | a ∈ A ∧ IsUnitIn R₀ a} := by
        rintro _ ⟨a, ⟨ha, hua⟩, rfl⟩ _ ⟨b, ⟨hb', hub⟩, rfl⟩
        exact ⟨a * b, ⟨A.mul_mem ha hb', mul_mem hua.1 hub.1, mul_ne_zero hua.2.1 hub.2.1,
          by rw [mul_inv]; exact mul_mem hua.2.2 hub.2.2⟩, map_mul _ _ _⟩
      obtain ⟨_, ⟨a, ⟨haA, haU⟩, rfl⟩, hu⟩ := ExtendedGrading.exists_mul_mem_spanIn_of_forall_mem_localizationAt hb hU1 hUm (P := S ^ r)
        (x := algebraMap K K' f) (fun Q hQ hQU => by
          have hR''B : localizationAt (radiusTorsorChart A m₁ m₂ r T) Q ∈ spec (radiusTorsorChart A m₁ m₂ r T) := ⟨Q, hQ, rfl⟩
          have hle := ExtendedGrading.le_comapBase_localizationAt hb hAB hR₀ (Q := Q) (fun a ha hua h hmem => hQU _ ⟨a, ⟨ha, hua⟩, rfl⟩ h hmem)
          have := hf.2 _ (hBX hR''B) hle
          rwa [hpow _ hR''B] at this)
      rw [← map_mul] at hu
      have hmem : a * f ∈ spanIn A Tg := by rw [hTgspan]; exact hdec _ hu
      have hmem' := CoherentIdeal.spanIn_subset_of_le hR₀A Tg hmem
      have e : f = a⁻¹ * (a * f) := by field_simp [haU.2.1]
      rw [e]
      exact Submodule.smul_mem (Submodule.span R₀ Tg) (⟨a⁻¹, haU.2.2⟩ : R₀) hmem'
    · intro hf
      refine Submodule.span_induction (p := fun x _ => x ∈ weightZeroPowIdeal F'.X Jp r R₀) ?_ ?_ ?_ ?_ hf
      · intro t ht
        refine ⟨hR₀A (hH0A (hTgH ht)), fun R'' hR'' hle => ?_⟩
        have hB := honB R₀ hR₀ R'' hR'' hle
        rw [hpow R'' hB]
        exact CoherentIdeal.spanIn_subset_of_le (RadiusTorsor.le_of_mem_spec hB) _ (hTgH ht).1
      · refine ⟨R₀.zero_mem, fun R'' _ _ => ?_⟩
        rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        refine ⟨R₀.add_mem hx.1 hy.1, fun R'' h hle => ?_⟩
        rw [map_add]; exact Submodule.add_mem _ (hx.2 R'' h hle) (hy.2 R'' h hle)
      · intro c x _ hx
        refine ⟨R₀.mul_mem c.2 hx.1, fun R'' h hle => ?_⟩
        show algebraMap K K' ((c : K) * x) ∈ (Submodule.span R'' (Jp R'') ^ r : Submodule R'' K')
        rw [map_mul]
        exact Submodule.smul_mem _ (⟨_, hle c.2⟩ : R'') (hx.2 R'' h hle)
  · obtain ⟨s, hs⟩ := hSne
    obtain ⟨l', hl'⟩ := hhom s hs
    obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
    obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
    have hew := F'.G.mul _ _ _ _ (ExtendedGrading.pow_mem_piece hl' r)
      (ExtendedGrading.zpow_mem_piece (ExtendedGrading.radiusTorsorUnit_mem_piece hup hTd hd₁ hd₂ r) (-(l' (Fin.last j))))
    have hlast : (r • l' + (-(l' (Fin.last j))) • (Fin.snoc (d₂ + -d₁) 0 + r • Fin.snoc 0 1 : Fin (j + 1) → ℤ))
        (Fin.last j) = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply]
      ring
    rw [← Fin.snoc_init_self (r • l' + _), hlast] at hew
    obtain ⟨f0, hf0⟩ := gradingWeightZeroMemRange k K K' j F.G F'.G T hTt hTa hup hTd _ _ hew
    have huB : IsUnitIn (radiusTorsorChart A m₁ m₂ r T) (radiusTorsorUnit m₁ m₂ r T) :=
      ⟨(RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1, RadiusTorsor.radiusTorsorUnit_ne_zero h₁ h₂ (RadiusTorsor.ne_zero_of_transcendental hTt),
        (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2⟩
    have heB := ExtendedGrading.isUnitIn_zpow huB (-(l' (Fin.last j)))
    have hf0I : algebraMap K K' f0 ∈ spanIn (radiusTorsorChart A m₁ m₂ r T) (S ^ r) := by
      rw [hf0, mul_comm]
      exact Submodule.smul_mem _ (⟨_, heB.1⟩ : radiusTorsorChart A m₁ m₂ r T)
        (Submodule.subset_span (Set.pow_mem_pow hs))
    have hf00 : f0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hf0
      exact mul_ne_zero (pow_ne_zero r (hS0 s hs)) heB.2.1 hf0.symm
    by_contra hall
    push Not at hall
    have h0 : f0 ∈ spanIn A Tg := by rw [hTgspan]; exact hdec f0 hf0I
    have hbot : Submodule.span A Tg = ⊥ := (Submodule.span_eq_bot).2 hall
    exact hf00 (by
      have : f0 ∈ Submodule.span A Tg := h0
      rw [hbot] at this
      exact (Submodule.mem_bot A).1 this)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
