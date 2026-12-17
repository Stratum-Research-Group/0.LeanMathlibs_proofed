import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorLinearCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.FlattenedFiberCoefficients
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] {L : Type u} [Field L] [Algebra k L]
  {n j : ℕ} (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] [Algebra k Q]

noncomputable abbrev boundedSubring : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.O.toSubring

noncomputable def taylorCoeffHom (ξ : G.E →+* Q) : boundedSubring G →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
  ((map ξ).comp G.taylor).comp (G.ψ.comp
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl })

lemma taylorCoeffHom_apply (ξ : G.E →+* Q) (x : boundedSubring G) : taylorCoeffHom G ξ x = map ξ (G.taylor (G.ψ ⟨x.1, x.2⟩)) := rfl

lemma hasBoundedCoeffs_fiberCoeff {f : MvPowerSeries (Fin n) P} {C : ℝ} (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (AffinoidFrames.frameCoeff hj f I) := ⟨C, fun J => by rw [coeff_fiberCoeff]; exact hf _⟩

lemma supNorm_fiberCoeff_le {f : MvPowerSeries (Fin n) P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (AffinoidFrames.frameCoeff hj f I) ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC fun J => by rw [coeff_fiberCoeff]; exact hf _

variable (η : L →ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hctr : IsContractivePolydiscMap ⊥ η Φ)
include hctr

lemma mem_fiberCoeffSubring (h : L) : Φ h ∈ fiberCoeffSubring hj (boundedSubring G) := fun I =>
  (G.O_eq _).2 (hasBoundedCoeffs_fiberCoeff hj (hctr.contr h) I)

variable (ξ : G.E →+* Q)
  (hξk : ∀ c : k, ξ (G.ψ (algebraMap P G.O (algebraMap k P c))) = algebraMap k Q c)

noncomputable def genericTaylorSystem (hac : IsAlgClosed P) : L →ₐ[k] MvPowerSeries (Fin n) Q :=
  { toRingHom := (flattenRingHom hj (taylorCoeffHom G ξ)).comp (Φ.toRingHom.codRestrict (fiberCoeffSubring hj (boundedSubring G)) (mem_fiberCoeffSubring hj G η Φ hctr))
    commutes' := by
      intro c
      have h1 : Φ (algebraMap k L c) = rename (baseEmbedding hj) (C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, rename_C]
      have hC : (C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ boundedSubring G := (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      have h2 : (Φ.toRingHom.codRestrict (fiberCoeffSubring hj (boundedSubring G)) (mem_fiberCoeffSubring hj G η Φ hctr)) (algebraMap k L c) =
          ⟨rename (baseEmbedding hj) (C (algebraMap k P c)), rename_mem_fiberCoeffSubring hj hC⟩ := Subtype.ext h1
      have h3 : (⟨(C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hC⟩ : G.O) =
          algebraMap P G.O (algebraMap k P c) :=
        Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C _ _ _).symm
      show flattenRingHom hj (taylorCoeffHom G ξ) _ = _
      rw [h2, flattenRingHom_rename hj (taylorCoeffHom G ξ) hC, taylorCoeffHom_apply]
      show rename (baseEmbedding hj) (map ξ (G.taylor (G.ψ ⟨(C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hC⟩))) = _
      rw [h3, taylorMap_algebraMap_eq_C hac, map_C, hξk, rename_C, MvPowerSeries.algebraMap_apply] }

lemma genericTaylorSystem_apply (hac : IsAlgClosed P) (h : L) :
    genericTaylorSystem hj G η Φ hctr ξ hξk hac h = flattenRingHom hj (taylorCoeffHom G ξ) ⟨Φ h, mem_fiberCoeffSubring hj G η Φ hctr h⟩ := rfl

lemma coeff_genericTaylorSystem (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    coeff K (genericTaylorSystem hj G η Φ hctr ξ hξk hac h) = ξ (coeff (baseExponent hj K)
      (G.taylor (G.ψ ⟨AffinoidFrames.frameCoeff hj (Φ h) (frameExponent j K), mem_fiberCoeffSubring hj G η Φ hctr h (frameExponent j K)⟩))) := by
  rw [genericTaylorSystem_apply, flattenRingHom_apply, coeff_flatten, taylorCoeffHom_apply, coeff_map]; rfl

lemma genericTaylorSystem_of_eq_rename (hac : IsAlgClosed P) (h : L) (β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβ : β ∈ G.O)
    (hh : Φ h = rename (baseEmbedding hj) β) :
    genericTaylorSystem hj G η Φ hctr ξ hξk hac h = rename (baseEmbedding hj) (map ξ (G.taylor (G.ψ ⟨β, hβ⟩))) := by
  rw [genericTaylorSystem_apply]
  have : (⟨Φ h, mem_fiberCoeffSubring hj G η Φ hctr h⟩ : fiberCoeffSubring hj (boundedSubring G)) =
      ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj (R := boundedSubring G) hβ⟩ := Subtype.ext hh
  rw [this, flattenRingHom_rename hj (taylorCoeffHom G ξ) hβ, taylorCoeffHom_apply]

variable (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
include hξ

lemma norm_coeff_genericTaylorSystem_le (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    ‖coeff K (genericTaylorSystem hj G η Φ hctr ξ hξk hac h)‖ ≤ ‖η h‖ := by
  rw [coeff_genericTaylorSystem, hξ]
  refine (G.norm_coeff_taylor_le _ _).trans ?_
  rw [G.iso]
  exact supNorm_fiberCoeff_le hj (norm_nonneg _) (hctr.contr h) _

lemma norm_constantCoeff_genericTaylorSystem (hac : IsAlgClosed P) (h : L) :
    ‖constantCoeff (genericTaylorSystem hj G η Φ hctr ξ hξk hac h)‖ = ‖η h‖ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_genericTaylorSystem, hξ, baseExponent_zero, coeff_zero_eq_constantCoeff_apply,
    G.constantCoeff_taylor, G.iso]
  apply le_antisymm (supNorm_fiberCoeff_le hj (norm_nonneg _) (hctr.contr h) _)
  have h0 : coeff 0 (AffinoidFrames.frameCoeff hj (Φ h) (frameExponent j 0)) = η h := by
    rw [coeff_fiberCoeff, fiberExponent_zero, show combineExponents hj (0 : Fin j →₀ ℕ) 0 = 0 by simp [combineExponents],
      coeff_zero_eq_constantCoeff_apply, hctr.const]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj (hctr.contr h) (frameExponent j 0)) 0
  rw [h0] at this
  exact this

omit hξ in
lemma killCompl_pd_mem (h : L) (c : Fin n) : killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h)) ∈ G.O := by
  refine (G.O_eq _).2 ⟨‖η h‖, fun J => ?_⟩
  rw [coeff_killCompl, coeff_pd, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)).trans
    (hctr.contr h _)

omit hξ in
lemma coeff_single_genericTaylorSystem (hac : IsAlgClosed P) (h : L) (c : Fin n) :
    coeff (Finsupp.single c 1) (genericTaylorSystem hj G η Φ hctr ξ hξk hac h) =
      ξ (G.ψ ⟨killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h)), killCompl_pd_mem hj G η Φ hctr h c⟩) := by
  by_cases hc : (c : ℕ) < j
  · have hcb : c = Fin.castLE hj ⟨c, hc⟩ := rfl
    have hmem0 := mem_fiberCoeffSubring hj G η Φ hctr h 0
    have hpd : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (⟨c, hc⟩ : Fin j) (AffinoidFrames.frameCoeff hj (Φ h) 0) ∈ G.O := by
      rw [← fiberCoeff_zero_formalPartialDeriv_castLE, fiberCoeff_zero_eq_killCompl_baseEmbedding, ← hcb]; exact killCompl_pd_mem hj G η Φ hctr h c
    rw [genericTaylorSystem_apply]
    conv_lhs => rw [hcb]
    rw [coeff_single_castLE_flattenRingHom, taylorCoeffHom_apply, coeff_map]
    erw [coeff_single_one_taylorMap_eq_pd hac G ⟨AffinoidFrames.frameCoeff hj (Φ h) 0, hmem0⟩ ⟨c, hc⟩ hpd]
    congr 2
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (⟨c, hc⟩ : Fin j) (AffinoidFrames.frameCoeff hj (Φ h) 0) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h))
    rw [← fiberCoeff_zero_formalPartialDeriv_castLE, fiberCoeff_zero_eq_killCompl_baseEmbedding, ← hcb]
  · set l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j := ⟨c, not_lt.1 hc⟩
    have hcl : c = l.1 := rfl
    rw [genericTaylorSystem_apply]
    conv_lhs => rw [hcl]
    rw [coeff_single_fiberVar_flattenRingHom, taylorCoeffHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor]
    congr 2
    apply Subtype.ext
    show AffinoidFrames.frameCoeff hj (Φ h) (Finsupp.single l 1) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h))
    rw [← fiberCoeff_zero_formalPartialDeriv_eq_fiberCoeff_single, fiberCoeff_zero_eq_killCompl_baseEmbedding]

noncomputable def linearTermMatrix (t' : Fin n → L) : Matrix (Fin n) (Fin n) G.O :=
  Matrix.of fun a c => ⟨killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ (t' a))), killCompl_pd_mem hj G η Φ hctr (t' a) c⟩

omit hξ in
lemma jacobianAtOrigin_genericTaylorSystem (hac : IsAlgClosed P) (t' : Fin n → L) :
    jacobianAtOrigin (fun a => genericTaylorSystem hj G η Φ hctr ξ hξk hac (t' a)) = ξ (G.ψ (linearTermMatrix hj G η Φ hctr t').det) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a c
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, linearTermMatrix]
  exact coeff_single_genericTaylorSystem hj G η Φ hctr ξ hξk hac (t' a) c

omit hξ in
lemma coe_det_linearTermMatrix (t' : Fin n → L) :
    ((linearTermMatrix hj G η Φ hctr t').det : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Φ (t' a)) := by
  have h1 : ((linearTermMatrix hj G η Φ hctr t').det : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = G.O.val (linearTermMatrix hj G η Φ hctr t').det := rfl
  rw [h1, AlgHom.map_det]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [AlgHom.map_det]
  rfl

lemma norm_jacobianAtOrigin_le_genericTaylorSystem (hac : IsAlgClosed P) (t' : Fin n → L) :
    ‖jacobianAtOrigin (fun a => Φ (t' a))‖ ≤ ‖jacobianAtOrigin (fun a => genericTaylorSystem hj G η Φ hctr ξ hξk hac (t' a))‖ := by
  rw [jacobianAtOrigin_genericTaylorSystem, hξ, G.iso, coe_det_linearTermMatrix]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Φ (t' a))) := by
    rw [← coe_det_linearTermMatrix hj G η Φ hctr t']; exact (G.O_eq _).1 (linearTermMatrix hj G η Φ hctr t').det.2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_jac] at this
  exact this

end
end Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorSystem
