import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DerivationPairing
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FlatteningHomomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] {L : Type u} [Field L] [Algebra k L]
  {n j : ℕ} (hj : j ≤ n) (G : GlobalFrames.GlobalFrame p j P) {Q : Type u} [NormedField Q] [Algebra k Q]

noncomputable abbrev residueRing : Subring (GlobalFrames.series j P) := G.O.toSubring

noncomputable def phiRing (ξ : G.E →+* Q) : residueRing G →+* GlobalFrames.series j Q :=
  ((map ξ).comp G.taylor).comp (G.ψ.comp
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl })

lemma map_apply (ξ : G.E →+* Q) (x : residueRing G) : phiRing G ξ x = map ξ (G.taylor (G.ψ ⟨x.1, x.2⟩)) := rfl

lemma hasBoundedCoeffs_sndCoeff {f : MvPowerSeries (Fin n) P} {C : ℝ} (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : valuationVector n j →₀ ℕ) : IsBounded (AffineSemistableModels.coordinateValuation hj f I) := ⟨C, fun J => by rw [sndCoeff_apply]; exact hf _⟩

lemma iSup_norm_coeff_le {f : MvPowerSeries (Fin n) P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : valuationVector n j →₀ ℕ) : supNorm (AffineSemistableModels.coordinateValuation hj f I) ≤ C :=
  SeriesComposition.supNorm_le hC fun J => by rw [sndCoeff_apply]; exact hf _

variable (η : L →ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hctr : IsContraction ⊥ η Φ)
include hctr

lemma mem_iff (h : L) : Φ h ∈ seriesRing hj (residueRing G) := fun I =>
  (G.O_eq _).2 (hasBoundedCoeffs_sndCoeff hj (hctr.contr h) I)

variable (ξ : G.E →+* Q)
  (hξk : ∀ c : k, ξ (G.ψ (algebraMap P G.O (algebraMap k P c))) = algebraMap k Q c)

noncomputable def firstOrderPhi (hac : IsAlgClosed P) : L →ₐ[k] MvPowerSeries (Fin n) Q :=
  { toRingHom := (flatHom hj (phiRing G ξ)).comp (Φ.toRingHom.codRestrict (seriesRing hj (residueRing G)) (mem_iff hj G η Φ hctr))
    commutes' := by
      intro c
      have h1 : Φ (algebraMap k L c) = rename (embedding hj) (C (algebraMap k P c) : GlobalFrames.series j P) := by
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, rename_C]
      have hC : (C (algebraMap k P c) : GlobalFrames.series j P) ∈ residueRing G := (G.O_eq _).2 (SeriesComposition.hasBoundedCoeffs_C _)
      have h2 : (Φ.toRingHom.codRestrict (seriesRing hj (residueRing G)) (mem_iff hj G η Φ hctr)) (algebraMap k L c) =
          ⟨rename (embedding hj) (C (algebraMap k P c)), rename_mem_subring hj hC⟩ := Subtype.ext h1
      have h3 : (⟨(C (algebraMap k P c) : GlobalFrames.series j P), hC⟩ : G.O) =
          algebraMap P G.O (algebraMap k P c) :=
        Subtype.ext (SeriesComposition.algebraMap_powerSeries _ _ _).symm
      show flatHom hj (phiRing G ξ) _ = _
      rw [h2, flattenHom_rename hj (phiRing G ξ) hC, map_apply]
      show rename (embedding hj) (map ξ (G.taylor (G.ψ ⟨(C (algebraMap k P c) : GlobalFrames.series j P), hC⟩))) = _
      rw [h3, taylor_C hac, map_C, hξk, rename_C, MvPowerSeries.algebraMap_apply] }

lemma firstOrderMap_apply (hac : IsAlgClosed P) (h : L) :
    firstOrderPhi hj G η Φ hctr ξ hξk hac h = flatHom hj (phiRing G ξ) ⟨Φ h, mem_iff hj G η Φ hctr h⟩ := rfl

lemma coeff_firstOrderMap (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    coeff K (firstOrderPhi hj G η Φ hctr ξ hξk hac h) = ξ (coeff (unitPart hj K)
      (G.taylor (G.ψ ⟨AffineSemistableModels.coordinateValuation hj (Φ h) (valuationPart j K), mem_iff hj G η Φ hctr h (valuationPart j K)⟩))) := by
  rw [firstOrderMap_apply, flattenHom_apply, coeff_flatten, map_apply, coeff_map]; rfl

lemma firstOrderMap_rename (hac : IsAlgClosed P) (h : L) (β : GlobalFrames.series j P) (hβ : β ∈ G.O)
    (hh : Φ h = rename (embedding hj) β) :
    firstOrderPhi hj G η Φ hctr ξ hξk hac h = rename (embedding hj) (map ξ (G.taylor (G.ψ ⟨β, hβ⟩))) := by
  rw [firstOrderMap_apply]
  have : (⟨Φ h, mem_iff hj G η Φ hctr h⟩ : seriesRing hj (residueRing G)) =
      ⟨rename (embedding hj) β, rename_mem_subring hj (R := residueRing G) hβ⟩ := Subtype.ext hh
  rw [this, flattenHom_rename hj (phiRing G ξ) hβ, map_apply]

variable (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
include hξ

lemma norm_coeff_le (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    ‖coeff K (firstOrderPhi hj G η Φ hctr ξ hξk hac h)‖ ≤ ‖η h‖ := by
  rw [coeff_firstOrderMap, hξ]
  refine (G.taylor_le _ _).trans ?_
  rw [G.iso]
  exact iSup_norm_coeff_le hj (norm_nonneg _) (hctr.contr h) _

lemma norm_constantCoeff_eq (hac : IsAlgClosed P) (h : L) :
    ‖constantCoeff (firstOrderPhi hj G η Φ hctr ξ hξk hac h)‖ = ‖η h‖ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_firstOrderMap, hξ, fstBlock_zero, coeff_zero_eq_constantCoeff_apply,
    G.taylor_coeff, G.iso]
  apply le_antisymm (iSup_norm_coeff_le hj (norm_nonneg _) (hctr.contr h) _)
  have h0 : coeff 0 (AffineSemistableModels.coordinateValuation hj (Φ h) (valuationPart j 0)) = η h := by
    rw [sndCoeff_apply, sndBlock_zero, show glue hj (0 : Fin j →₀ ℕ) 0 = 0 by simp [glue],
      coeff_zero_eq_constantCoeff_apply, hctr.const]
  have := SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sndCoeff hj (hctr.contr h) (valuationPart j 0)) 0
  rw [h0] at this
  exact this

omit hξ in
lemma evalSndZero_pderiv_mem (h : L) (c : Fin n) : killCompl (embedding hj) (pairing c (Φ h)) ∈ G.O := by
  refine (G.O_eq _).2 ⟨‖η h‖, fun J => ?_⟩
  rw [coeff_killCompl, coeff_pderiv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)).trans
    (hctr.contr h _)

omit hξ in
lemma coeff_single_firstOrderMap (hac : IsAlgClosed P) (h : L) (c : Fin n) :
    coeff (Finsupp.single c 1) (firstOrderPhi hj G η Φ hctr ξ hξk hac h) =
      ξ (G.ψ ⟨killCompl (embedding hj) (pairing c (Φ h)), evalSndZero_pderiv_mem hj G η Φ hctr h c⟩) := by
  by_cases hc : (c : ℕ) < j
  · have hcb : c = Fin.castLE hj ⟨c, hc⟩ := rfl
    have hmem0 := mem_iff hj G η Φ hctr h 0
    have hpd : pairing (⟨c, hc⟩ : Fin j) (AffineSemistableModels.coordinateValuation hj (Φ h) 0) ∈ G.O := by
      rw [← sndCoeff_pderiv_fst, sndCoeff_zero_eq_evalSndZero, ← hcb]; exact evalSndZero_pderiv_mem hj G η Φ hctr h c
    rw [firstOrderMap_apply]
    conv_lhs => rw [hcb]
    rw [coeff_single_flattenHom_fst, map_apply, coeff_map]
    erw [taylor_linear hac G ⟨AffineSemistableModels.coordinateValuation hj (Φ h) 0, hmem0⟩ ⟨c, hc⟩ hpd]
    congr 2
    apply Subtype.ext
    show pairing (⟨c, hc⟩ : Fin j) (AffineSemistableModels.coordinateValuation hj (Φ h) 0) = killCompl (embedding hj) (pairing c (Φ h))
    rw [← sndCoeff_pderiv_fst, sndCoeff_zero_eq_evalSndZero, ← hcb]
  · set l : valuationVector n j := ⟨c, not_lt.1 hc⟩
    have hcl : c = l.1 := rfl
    rw [firstOrderMap_apply]
    conv_lhs => rw [hcl]
    rw [coeff_single_flattenHom_snd, map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, G.taylor_coeff]
    congr 2
    apply Subtype.ext
    show AffineSemistableModels.coordinateValuation hj (Φ h) (Finsupp.single l 1) = killCompl (embedding hj) (pairing c (Φ h))
    rw [← sndCoeff_pderiv_snd, sndCoeff_zero_eq_evalSndZero]

noncomputable def linearMap (t' : Fin n → L) : Matrix (Fin n) (Fin n) G.O :=
  Matrix.of fun a c => ⟨killCompl (embedding hj) (pairing c (Φ (t' a))), evalSndZero_pderiv_mem hj G η Φ hctr (t' a) c⟩

omit hξ in
lemma linearMap_apply_eq (hac : IsAlgClosed P) (t' : Fin n → L) :
    linearPart (fun a => firstOrderPhi hj G η Φ hctr ξ hξk hac (t' a)) = ξ (G.ψ (linearMap hj G η Φ hctr t').det) := by
  unfold linearPart
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a c
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, linearMap]
  exact coeff_single_firstOrderMap hj G η Φ hctr ξ hξk hac (t' a) c

omit hξ in
lemma coe_det_linearMap (t' : Fin n → L) :
    ((linearMap hj G η Φ hctr t').det : GlobalFrames.series j P) = killCompl (embedding hj) (GlobalFrames.jacobian fun a => Φ (t' a)) := by
  have h1 : ((linearMap hj G η Φ hctr t').det : GlobalFrames.series j P) = G.O.val (linearMap hj G η Φ hctr t').det := rfl
  rw [h1, AlgHom.map_det]
  unfold GlobalFrames.jacobian
  rw [AlgHom.map_det]
  rfl

lemma norm_linearPart_le (hac : IsAlgClosed P) (t' : Fin n → L) :
    ‖linearPart (fun a => Φ (t' a))‖ ≤ ‖linearPart (fun a => firstOrderPhi hj G η Φ hctr ξ hξk hac (t' a))‖ := by
  rw [linearMap_apply_eq, hξ, G.iso, coe_det_linearMap]
  have hb : IsBounded (killCompl (embedding hj) (GlobalFrames.jacobian fun a => Φ (t' a))) := by
    rw [← coe_det_linearMap hj G η Φ hctr t']; exact (G.O_eq _).1 (linearMap hj G η Φ hctr t').det.2
  have := SeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_jacobian] at this
  exact this

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations
