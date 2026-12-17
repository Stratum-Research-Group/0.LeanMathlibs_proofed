import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ValuationOverBlowupPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousUnitOnFiber
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorWeightZeroRange
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise
universe u

namespace WeightZeroPowerIdeal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_spanIn_singleton {R : Subalgebra k K} {c a : K} (hc : c ∈ R) : c * a ∈ spanIn R {a} :=
  Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, rfl⟩

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R' (spanIn R S) = spanIn R' S :=
  Set.Subset.antisymm (RadiusTorsor.spanIn_subset_spanIn (RadiusTorsor.spanIn_mono h subset_rfl))
    (RadiusTorsor.spanIn_mono le_rfl Submodule.subset_span)

theorem pow_subset_spanIn_singleton_pow {R : Subalgebra k K} {S : Set K} {t : K} (hS : S ⊆ spanIn R {t}) (n : ℕ) :
    S ^ n ⊆ spanIn R {t ^ n} := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero, Set.mem_one] at hp
    subst hp
    rw [pow_zero]
    exact Submodule.subset_span rfl
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hp
    obtain ⟨x, hx, rfl⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn (ih ha)
    obtain ⟨y, hy, rfl⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn (hS hb)
    rw [show x * t ^ n * (y * t) = (x * y) * t ^ (n + 1) by ring]
    exact mul_mem_spanIn_singleton (mul_mem hx hy)

theorem idealPow_eq_spanIn_pow {J : IdealSheaf k K} {R : Subalgebra k K} {S : Set K} (h : J R = spanIn R S) (n : ℕ) :
    idealPow J n R = spanIn R (S ^ n) := by
  show ((Submodule.span R (J R) ^ n : Submodule R K) : Set K) = (Submodule.span R (S ^ n) : Set K)
  rw [h]
  show ((Submodule.span R (Submodule.span R S : Set K) ^ n : Submodule R K) : Set K) = _
  rw [Submodule.span_span, Submodule.span_pow]

theorem pow_mem_piece {j : ℕ} {G : TorusGrading k K j} {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℕ) :
    x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem zpow_mem_piece {j : ℕ} {G : TorusGrading k K j} {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℤ) :
    x ^ n ∈ G.pc (n • l) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, natCast_zsmul]; exact pow_mem_piece hx m
  · rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]; exact G.inv _ _ (pow_mem_piece hx m)

theorem isUnitIn_zpow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  have hp : ∀ m : ℕ, IsUnitIn R (x ^ m) := fun m =>
    ⟨pow_mem h.1 m, pow_ne_zero m h.2.1, by rw [← inv_pow]; exact pow_mem h.2.2 m⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact hp m
  · rw [zpow_neg, zpow_natCast]
    exact ⟨(hp m).2.2, inv_ne_zero (hp m).2.1, by rw [inv_inv]; exact (hp m).1⟩

theorem exists_ne_zero_mem_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) [FaithfulSMul k K] {W : PointSpace k K} {J : IdealSheaf k K}
    (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) : ∃ f ∈ J R, f ≠ 0 := by
  have hWo : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hW hR⟩
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt hWo hJ hR
  exact ⟨f, by rw [hJT]; exact Submodule.subset_span hfT, hf0⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem isHomogeneous_mapToExtensionField (hgr : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)}
    (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) {A : Subalgebra k K} (hA : G.IsHomogeneous A) :
    G'.IsHomogeneous (mapToExtensionField A) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, c, hc, rfl⟩ := hgr.decomp hA ha
  rw [map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem (Fin.snoc l 0)
  exact Submodule.mem_inf.2 ⟨hup l _ (hc l).1, ⟨c l, (hc l).2, rfl⟩⟩

theorem radiusTorsorUnit_mem_piece {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'}
    (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) (hTd : T ∈ G'.pc (Fin.snoc 0 1))
    {m₁ m₂ : K} {d₁ d₂ : Fin j → ℤ} (hd₁ : m₁ ∈ G.pc d₁) (hd₂ : m₂ ∈ G.pc d₂) (r : ℕ) :
    radiusTorsorUnit m₁ m₂ r T ∈ G'.pc (Fin.snoc (d₂ + -d₁) 0 + r • Fin.snoc 0 1) := by
  unfold radiusTorsorUnit
  rw [div_eq_mul_inv]
  exact G'.mul _ _ _ _ (hup _ _ (G.mul _ _ _ _ hd₂ (G.inv _ _ hd₁))) (pow_mem_piece hTd r)

theorem isHomogeneous_radiusTorsorChart (hgr : GradingProperties k) (hni : NormalizationInvariant k) {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {N D : IdealSheaf k K}
    {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (hD : IsRadiusTorsorChartData G V' N D A m₁ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0) (hr : 0 < r) (hq : m₁ / m₂ ∈ A) (hTK : IntermediateField.adjoin K {T} = ⊤)
    {G' : TorusGrading k K' (j + 1)} (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) : G'.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
  obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
  have hu : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T) := ⟨_, radiusTorsorUnit_mem_piece hup hTd hd₁ hd₂ r⟩
  have hui : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T)⁻¹ := by
    obtain ⟨l, hl⟩ := hu
    exact ⟨-l, G'.inv _ _ hl⟩
  have hT : IsHomogeneous G' T := ⟨_, hTd⟩
  have hBi : G'.IsHomogeneous (RadiusTorsor.laurentAdjoinWithVariable A m₁ m₂ r T) := hgr.adjoin (isHomogeneous_mapToExtensionField hgr hup hD.2.1) (by
    rintro x (hx | hx | hx)
    · rw [hx]; exact hu
    · rw [hx]; exact hui
    · rw [Set.mem_singleton_iff.1 hx]; exact hT)
  have hfr : IsFractionField (RadiusTorsor.laurentAdjoinWithVariable A m₁ m₂ r T) :=
    RadiusTorsor.isFractionField_of_le hD.1.2.1 hTK (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  have hinv := hni hBi (RadiusTorsor.laurentAdjoinWithVariable_fg hD.1.1 m₁ m₂ r T) hfr
  rw [RadiusTorsor.normalization_laurentAdjoinWithVariable h₁ h₂ hr hq] at hinv
  exact hinv
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem exists_spanIn_eq_pow_mul_isUnitIn_weightZeroPowIdeal (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k)
    (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
    {F' : EquivariantBoundaryVariety k K' (j + 1)} {Jp : IdealSheaf k K'} (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Jp) {R' : Subalgebra k K'}
    (hR' : R' ∈ F'.X) : ∃ S : Set K', S ⊆ R' ∧ Jp R' = spanIn R' S ∧
      ∀ s ∈ S, ∃ f ∈ weightZeroPowIdeal F'.X Jp r (comapBase (K := K) R'), ∃ e : K', IsUnitIn R' e ∧ algebraMap K K' f = s ^ r * e := by
  have hVv := TorsorBlowupDescent.isNormalVariety_of_torsorDescentHypotheses hv hN H
  obtain ⟨hW, hV', hne, hinv, hr, ht, htors, hJ⟩ := id H
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' Nn Dd r := ⟨hW, hV', hne, hinv, hr, ht⟩
  obtain ⟨hTt, hTa, hX, -, -, hup, hTd, hU⟩ := id htors
  have hR't : R' ∈ radiusTorsorOfIdeals F.G V' Nn Dd r T := hX ▸ hR'
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR't
  obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1
  have hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) := RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTa
  have hBi : F'.G.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := isHomogeneous_radiusTorsorChart hgr hni hD h₁ h₂ hr hq hTa hup hTd
  have hBX : spec (radiusTorsorChart A m₁ m₂ r T) ⊆ F'.X := by
    rw [hX]; exact fun R hR => ⟨A, m₁, m₂, hD, hR⟩
  obtain ⟨S, -, ⟨hSB, hgen⟩, hhom, -, -⟩ := hI.inv_fin hJ.1 hJ.2.1 hBc hBi hBX
  have hBR' : radiusTorsorChart A m₁ m₂ r T ≤ R' := RadiusTorsor.le_of_mem_spec hRB
  have hAR' : A ≤ comapBase (K := K) R' := fun a ha => hBR' (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩)
  have hu' : ∀ R'' ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R'' (radiusTorsorUnit m₁ m₂ r T) := hU A m₁ m₂ hD
  refine ⟨S, fun x hx => hBR' (hSB hx), hgen R' hRB, fun s hs => ?_⟩
  obtain ⟨l', hl'⟩ := hhom s hs
  obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
  obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
  have hew := F'.G.mul _ _ _ _ (pow_mem_piece hl' r)
    (zpow_mem_piece (radiusTorsorUnit_mem_piece hup hTd hd₁ hd₂ r) (-(l' (Fin.last j))))
  have hlast : (r • l' + (-(l' (Fin.last j))) • (Fin.snoc (d₂ + -d₁) 0 + r • Fin.snoc 0 1 : Fin (j + 1) → ℤ))
      (Fin.last j) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply]
    ring
  obtain ⟨f, hf⟩ := torsorWeightZeroMemRange k K K' j F W V' Nn Dd r T F' Jp H _ _ hew hlast
  have heU : IsUnitIn R' (radiusTorsorUnit m₁ m₂ r T ^ (-(l' (Fin.last j)))) := isUnitIn_zpow (hu' R' hRB) _
  refine ⟨f, ⟨?_, fun R'' hR'' hle => ?_⟩, _, heU, hf.symm⟩
  · show algebraMap K K' f ∈ R'
    rw [← hf]; exact mul_mem (pow_mem (hBR' (hSB hs)) r) heU.1
  · have hR''t : R'' ∈ radiusTorsorOfIdeals F.G V' Nn Dd r T := hX ▸ hR''
    obtain ⟨baseChart, n₁, n₂, hD0, hR''B⟩ := hR''t
    have hdV : comapBase (K := K) R'' ∈ V' :=
      hD0.2.2.1 (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hb hk K j F W V' Nn Dd r hH K' T hTt hTa R'' (hX ▸ hR'') baseChart n₁ n₂ hD0 hR''B)
    have hdA : comapBase (K := K) R'' ∈ spec A := hv.chart_mem hVv hD.2.2.1 hdV (hAR'.trans hle)
    have hR''B' : R'' ∈ spec (radiusTorsorChart A m₁ m₂ r T) :=
      LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH hTt hTa hD0 hD hR''B hdA
    have hsJ : s ∈ Jp R'' := by rw [hgen R'' hR''B']; exact Submodule.subset_span hs
    have heR := (isUnitIn_zpow (hu' R'' hR''B') (-(l' (Fin.last j)))).1
    show algebraMap K K' f ∈ (Submodule.span R'' (Jp R'') ^ r : Submodule R'' K')
    rw [← hf, mul_comm]
    exact Submodule.smul_mem _ (⟨_, heR⟩ : R'') (Submodule.pow_mem_pow _ (Submodule.subset_span hsJ) r)
end
end WeightZeroPowerIdeal

variable (k : Type u) [CommRing k]

theorem weightZeroIdealPrincipalOnBlowup_of_normalizedBlowupProperties (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupProperties k) (hI : IdealSheafProperties k) (hK : KrullDomainProperty k)
    (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) : WeightZeroIdealPrincipalOnBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H R' hR' R hR hSR
  have hJ := H.2.2.2.2.2.2.2
  have hWv := (TorsorBlowupDescent.isNormalVariety_normalizedBlowup_and_isModification hN H).1
  have hVv := TorsorBlowupDescent.isNormalVariety_of_torsorDescentHypotheses hV hN H
  have hloc : IsLocalSubalgebra R' := TorsorBlowupDescent.isLocalSubalgebra_of_mem hB hV hWv hR'
  obtain ⟨R0, hR0, _, _, _, _, _, _, hdom⟩ := id hR'
  have hR0V := comapBaseMemOfTorsorPoint_of_comapBaseMemSpecOfTorsorChart k (comapBaseMemSpecOfTorsorChart_of_krullDomainProperty k hB hK) K K' j F W V' Nn Dd r T F' Jp H R0 hR0
  have hSd : Dominates (comapBase (K := K) R') (comapBase (K := K) R0) := TorsorBlowupDescent.dominates_comapBase hdom
  have hRe : comapBase (K := K) R0 = R := hV.dom_eq hVv hR0V hR (TorsorBlowupDescent.isLocalSubalgebra_comapBase hloc) hSd hSR
  obtain ⟨S0, -, hS0g, hS0⟩ := WeightZeroPowerIdeal.exists_spanIn_eq_pow_mul_isUnitIn_weightZeroPowIdeal hB hV hK hnf hni hG hI hN H hR0
  rw [hRe] at hS0
  obtain ⟨g, hg⟩ := (hN.var F'.var hJ.1).2.2.1 R' hR'
  have hpull : pullback F'.X Jp R' = spanIn R' S0 := by
    rw [hI.pull_at F'.var hR0 hloc hdom, hS0g]; exact WeightZeroPowerIdeal.spanIn_spanIn_of_le hdom.1 S0
  rw [hpull] at hg
  obtain ⟨f0, hf0J, hf00⟩ := WeightZeroPowerIdeal.exists_ne_zero_mem_of_isCoherentIdeal hV hI F'.var hJ.1 hR0
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : f0 ∈ spanIn R' S0 := by
      rw [← WeightZeroPowerIdeal.spanIn_spanIn_of_le hdom.1 S0, ← hS0g]; exact Submodule.subset_span hf0J
    rw [hg] at h1
    obtain ⟨c, -, hc⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn h1
    exact hf00 (by rw [hc, mul_zero])
  obtain ⟨t, htS, ht0, hgt⟩ := hB.gen_of_princ hloc hg0 hg
  obtain ⟨c, hcJ, e, he, hce⟩ := hS0 t htS
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hce
    exact mul_ne_zero (pow_ne_zero r ht0) he.2.1 hce.symm
  refine ⟨c, Set.Subset.antisymm (RadiusTorsor.spanIn_subset_spanIn fun f hf => ?_)
    (RadiusTorsor.spanIn_mono le_rfl (Set.singleton_subset_iff.2 hcJ))⟩
  have h1 : algebraMap K K' f ∈ idealPow Jp r R0 := hf.2 R0 hR0 hRe.ge
  rw [WeightZeroPowerIdeal.idealPow_eq_spanIn_pow hS0g] at h1
  have h2 : S0 ^ r ⊆ spanIn R' {t ^ r} :=
    WeightZeroPowerIdeal.pow_subset_spanIn_singleton_pow (fun s hs => by rw [← hgt]; exact Submodule.subset_span hs) r
  have h3 : algebraMap K K' f ∈ spanIn R' {t ^ r} :=
    RadiusTorsor.spanIn_subset_spanIn h2 (RadiusTorsor.spanIn_mono hdom.1 subset_rfl h1)
  obtain ⟨y, hy, hfy⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn h3
  have hmem : f / c ∈ comapBase (K := K) R' := by
    rw [TorsorBlowupDescent.mem_comapBase, map_div₀, hfy, hce]
    have he0 := he.2.1
    have ht0' : t ^ r ≠ 0 := pow_ne_zero r ht0
    rw [show y * t ^ r / (t ^ r * e) = y * e⁻¹ by field_simp]
    exact mul_mem hy (hdom.1 he.2.2)
  rw [show f = f / c * c by field_simp]
  exact WeightZeroPowerIdeal.mul_mem_spanIn_singleton hmem

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
