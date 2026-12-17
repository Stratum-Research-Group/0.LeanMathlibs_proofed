import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PreimageResidueSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem isUnitIn_residueSubalgebra_iff (hρ : IsResidueMap O ρ) {R : Subalgebra k K} (hRO : R ≤ O) (hl : IsLocalSubalgebra R) {x : K} (hx : x ∈ R) :
    IsUnitIn (residueSubalgebra O ρ R) (ρ ⟨x, hRO hx⟩) ↔ IsUnitIn R x := by
  constructor
  · intro h
    exact isUnitIn_of_isUnitIn_map hρ.2 hRO hl ⟨x, hRO hx⟩ hx h
  · intro h
    have hO : IsUnitIn O ((⟨x, hRO hx⟩ : O) : K) := ⟨hRO hx, h.2.1, hRO h.2.2⟩
    refine ⟨apply_mem_residueSubalgebra hRO hx, ?_, ?_⟩
    · intro h0
      exact ((hρ.2 _).1 h0) hO
    · rw [← apply_inv hO]
      exact apply_mem_residueSubalgebra hRO h.2.2

theorem isUnitIn_iff_of_dominates {L : Type u} [Field L] [Algebra k L] {S T : Subalgebra k L} (h : Dominates S T) {z : L}
    (hz : z ∈ T) : IsUnitIn S z ↔ IsUnitIn T z := by
  constructor
  · intro hu
    by_contra hn
    exact (h.2 ⟨hz, hn⟩).2 hu
  · intro hu
    exact ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩

theorem forall_mem_spanIn_not_isUnitIn {L : Type u} [Field L] [Algebra k L] {S : Subalgebra k L} (hS : IsLocalSubalgebra S) {G : Set L}
    (hG : ∀ g ∈ G, g ∈ S ∧ ¬ IsUnitIn S g) : ∀ f ∈ spanIn S G, f ∈ S ∧ ¬ IsUnitIn S f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy =>
    refine ⟨add_mem hx.1 hy.1, fun hu => ?_⟩
    have h0 : x + y ≠ 0 := hu.2.1
    have hz : x * (x + y)⁻¹ ∈ S := mul_mem hx.1 hu.2.2
    rcases hS _ hz with h | h
    · apply hx.2
      have := isUnitIn_mul h hu
      rwa [mul_assoc, inv_mul_cancel₀ h0, mul_one] at this
    · apply hy.2
      have := isUnitIn_mul h hu
      rwa [show (1 - x * (x + y)⁻¹) * (x + y) = y by field_simp; ring] at this
  | smul a x _ hx =>
    refine ⟨mul_mem a.2 hx.1, fun hu => hx.2 ?_⟩
    have ha0 : (a : L) ≠ 0 := fun h0 => hu.2.1 (by simp [Algebra.smul_def, h0])
    have e : (a : L) • x = (a : L) * x := rfl
    refine ⟨hx.1, fun h0 => hu.2.1 (by rw [Subalgebra.smul_def, h0, smul_zero]), ?_⟩
    have : x⁻¹ = (a : L) * ((a : L) • x)⁻¹ := by
      rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [this]
    exact mul_mem a.2 hu.2.2

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem map_mem_point_of_residueSubalgebra_eq {Rw : Subalgebra k K} (hRO : Rw ≤ O) {w' : LocalSeminorm k KH} (hres : residueSubalgebra O ρ Rw = w'.R) {x : K}
    (hx : x ∈ Rw) : ρ ⟨x, hRO hx⟩ ∈ w'.R := by
  rw [← hres]
  exact apply_mem_residueSubalgebra hRO hx

open Classical in
noncomputable def liftAlongResidueMap (hρ : IsResidueMap O ρ) {Rw : Subalgebra k K} (hRO : Rw ≤ O) (hl : IsLocalSubalgebra Rw) (w' : LocalSeminorm k KH)
    (hres : residueSubalgebra O ρ Rw = w'.R) : LocalSeminorm k K where
  R := Rw
  v x := if hx : x ∈ Rw then w'.v (ρ ⟨x, hRO hx⟩) else 0
  junk x hx := by simp [hx]
  nonneg x := by
    split_ifs
    · exact w'.nonneg _
    · exact le_rfl
  one := by
    rw [dif_pos (one_mem Rw)]
    show w'.v (ρ 1) = 1
    rw [map_one]; exact w'.one
  mul x hx y hy := by
    rw [dif_pos (mul_mem hx hy), dif_pos hx, dif_pos hy]
    show w'.v (ρ (⟨x, hRO hx⟩ * ⟨y, hRO hy⟩)) = _
    rw [map_mul]; exact w'.mul _ (map_mem_point_of_residueSubalgebra_eq hRO hres hx) _ (map_mem_point_of_residueSubalgebra_eq hRO hres hy)
  add x hx y hy := by
    rw [dif_pos (add_mem hx hy), dif_pos hx, dif_pos hy]
    show w'.v (ρ (⟨x, hRO hx⟩ + ⟨y, hRO hy⟩)) ≤ _
    rw [map_add]; exact w'.add _ (map_mem_point_of_residueSubalgebra_eq hRO hres hx) _ (map_mem_point_of_residueSubalgebra_eq hRO hres hy)
  triv c := by
    rw [dif_pos (Subalgebra.algebraMap_mem Rw c)]
    show w'.v (ρ (algebraMap k O c)) ≤ 1
    rw [AlgHom.commutes]; exact w'.triv c
  supp x hx := by
    rw [dif_pos hx, w'.supp _ (map_mem_point_of_residueSubalgebra_eq hRO hres hx), ← isUnitIn_residueSubalgebra_iff hρ hRO hl hx, hres]

theorem liftAlongResidueMap_point (hρ : IsResidueMap O ρ) {Rw : Subalgebra k K} (hRO : Rw ≤ O) (hl : IsLocalSubalgebra Rw) (w' : LocalSeminorm k KH)
    (hres : residueSubalgebra O ρ Rw = w'.R) : (liftAlongResidueMap hρ hRO hl w' hres).R = Rw := rfl

theorem liftAlongResidueMap_apply (hρ : IsResidueMap O ρ) {Rw : Subalgebra k K} (hRO : Rw ≤ O) (hl : IsLocalSubalgebra Rw) (w' : LocalSeminorm k KH)
    (hres : residueSubalgebra O ρ Rw = w'.R) {x : K} (hx : x ∈ Rw) : (liftAlongResidueMap hρ hRO hl w' hres).v x = w'.v (ρ ⟨x, hRO hx⟩) :=
  dif_pos hx

theorem liftAlongResidueMap_pointOverResidue (hρ : IsResidueMap O ρ) {Rw : Subalgebra k K} (hRO : Rw ≤ O) (hl : IsLocalSubalgebra Rw) (w' : LocalSeminorm k KH)
    (hres : residueSubalgebra O ρ Rw = w'.R) : PointOverResidue O ρ (liftAlongResidueMap hρ hRO hl w' hres) w' :=
  ⟨hRO, hres.symm, fun x hx => liftAlongResidueMap_apply hρ hRO hl w' hres hx⟩

theorem liftAlongResidueMap_isCentredAt_of_dominates (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) {W : PointSpace k K} (hW : IsNormalVariety W) {Rw : Subalgebra k K}
    (hRwW : Rw ∈ W) (hRO : Rw ≤ O) (hl : IsLocalSubalgebra Rw) (w' : LocalSeminorm k KH) (hres : residueSubalgebra O ρ Rw = w'.R) (hl' : IsLocalSubalgebra w'.R)
    {R : Subalgebra k K} (hR : R ∈ W) (hRO' : R ≤ O) (hlR : IsLocalSubalgebra R) {S : Subalgebra k KH}
    (hS : Dominates S (residueSubalgebra O ρ R)) (hc : w'.IsCentredAt S) : (liftAlongResidueMap hρ hRO hl w' hres).IsCentredAt R := by
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hl'
  obtain ⟨V, hV, hVd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates w'.R
  have hle : R ≤ Rw := le_of_residueSubalgebra_le_of_dominates hρ hO hW hR hRwW hRO' hRO hl hV (hS.1.trans (hc.1.trans hVd.1))
    (by rw [hres]; exact hVd)
  refine ⟨hle, fun f hf => ?_⟩
  rw [liftAlongResidueMap_apply hρ hRO hl w' hres (hle hf)]
  have hfS : ρ ⟨f, hRO (hle hf)⟩ ∈ S := hS.1 (apply_mem_residueSubalgebra hRO' hf)
  obtain ⟨h1, h2⟩ := hc.2 _ hfS
  refine ⟨h1, ?_⟩
  rw [h2, isUnitIn_iff_of_dominates hS (apply_mem_residueSubalgebra hRO' hf), isUnitIn_residueSubalgebra_iff hρ hRO' hlR hf]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
