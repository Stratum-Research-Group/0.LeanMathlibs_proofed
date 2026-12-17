import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExtendedGrading
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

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
    obtain ⟨l, hl⟩ := hu; exact ⟨-l, G'.inv _ _ hl⟩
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
end ExtendedGrading

variable (k : Type u) [CommRing k]

theorem idealGeneratedByRootsOfWeightZero_of_weightZeroMemRange (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k)
    (hI : IdealSheafProperties k) (hM : ModelProperties k) (hTr : RadiusTorsorRestrictMemSpecOfMemChart k) (hW0 : GradingWeightZeroMemRange k) : IdealGeneratedByRootsOfWeightZero k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H R' hR'
  obtain ⟨hW, hV', hne, hinv, hr, ht, htors, hJ⟩ := H
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W V' Nn Dd r := ⟨hW, hV', hne, hinv, hr, ht⟩
  obtain ⟨hTt, hTa, hX, -, -, hup, hTd, hU⟩ := htors
  have hWv : IsNormalVariety W := (hM.var hW).1
  have hR't : R' ∈ radiusTorsorOfIdeals F.G V' Nn Dd r T := hX ▸ hR'
  obtain ⟨A, m₁, m₂, hD, hRB⟩ := hR't
  obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1
  have hBc : IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) := RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTa
  have hBi : F'.G.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := ExtendedGrading.isHomogeneous_radiusTorsorChart hgr hni hD h₁ h₂ hr hq hTa hup hTd
  have hBX : spec (radiusTorsorChart A m₁ m₂ r T) ⊆ F'.X := by
    rw [hX]; exact fun R hR => ⟨A, m₁, m₂, hD, hR⟩
  obtain ⟨S, hSf, ⟨hSB, hgen⟩, hhom, -, hSne⟩ := hI.inv_fin hJ.1 hJ.2.1 hBc hBi hBX
  have hBR' : radiusTorsorChart A m₁ m₂ r T ≤ R' := RadiusTorsor.le_of_mem_spec hRB
  have hAR' : A ≤ comapBase (K := K) R' := fun a ha => hBR' (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩)
  have hu' : ∀ R'' ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R'' (radiusTorsorUnit m₁ m₂ r T) := hU A m₁ m₂ hD
  refine ⟨S, hSf, hSne, fun x hx => hBR' (hSB hx), hgen R' hRB, fun s hs => ?_⟩
  obtain ⟨l', hl'⟩ := hhom s hs
  obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
  obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
  have hew := F'.G.mul _ _ _ _ (ExtendedGrading.pow_mem_piece hl' r) (ExtendedGrading.zpow_mem_piece (ExtendedGrading.radiusTorsorUnit_mem_piece hup hTd hd₁ hd₂ r) (-(l' (Fin.last j))))
  have hlast : (r • l' + (-(l' (Fin.last j))) • (Fin.snoc (d₂ + -d₁) 0 + r • Fin.snoc 0 1 : Fin (j + 1) → ℤ))
      (Fin.last j) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply]
    ring
  rw [← Fin.snoc_init_self (r • l' + _), hlast] at hew
  obtain ⟨f, hf⟩ := hW0 K K' j F.G F'.G T hTt hTa hup hTd _ _ hew
  have heU : IsUnitIn R' (radiusTorsorUnit m₁ m₂ r T ^ (-(l' (Fin.last j)))) := ExtendedGrading.isUnitIn_zpow (hu' R' hRB) _
  refine ⟨f, ⟨?_, fun R'' hR'' hle => ?_⟩, _, heU, hf⟩
  · show algebraMap K K' f ∈ R'
    rw [hf]; exact mul_mem (pow_mem (hBR' (hSB hs)) r) heU.1
  · have hR''t : R'' ∈ radiusTorsorOfIdeals F.G V' Nn Dd r T := hX ▸ hR''
    obtain ⟨baseChart, n₁, n₂, hD0, hR''B⟩ := hR''t
    have hdW : comapBase (K := K) R'' ∈ W :=
      hV'.1 (hD0.2.2.1 (hTr K j F W V' Nn Dd r hH K' T hTt hTa R'' (hX ▸ hR'') baseChart n₁ n₂ hD0 hR''B))
    have hdA : comapBase (K := K) R'' ∈ spec A := hv.chart_mem hWv (hD.2.2.1.trans hV'.1) hdW (hAR'.trans hle)
    have hR''B' : R'' ∈ spec (radiusTorsorChart A m₁ m₂ r T) := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hH hTt hTa hD0 hD hR''B hdA
    have hsJ : s ∈ Jp R'' := by rw [hgen R'' hR''B']; exact Submodule.subset_span hs
    have heR := (ExtendedGrading.isUnitIn_zpow (hu' R'' hR''B') (-(l' (Fin.last j)))).1
    show algebraMap K K' f ∈ (Submodule.span R'' (Jp R'') ^ r : Submodule R'' K')
    rw [hf, mul_comm]
    exact Submodule.smul_mem _ (⟨_, heR⟩ : R'') (Submodule.pow_mem_pow _ (Submodule.subset_span hsJ) r)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
