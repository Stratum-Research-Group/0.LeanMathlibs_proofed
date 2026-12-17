import Desingularization.LogResolution.IsometricExtensions.LinearTaylorCoefficient
import Desingularization.LogResolution.IsometricExtensions.FlattenFiberCoeff
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] {L : Type u} [Field L] [Algebra k L]
  {n j : ℕ} (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] [Algebra k Q]

noncomputable abbrev boundedSubring : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.O.toSubring

noncomputable def coeffTaylorMap (ξ : G.E →+* Q) : boundedSubring G →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
  ((map ξ).comp G.taylor).comp (G.ψ.comp
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl })

lemma coeffTaylorMap_apply (ξ : G.E →+* Q) (x : boundedSubring G) : coeffTaylorMap G ξ x = map ξ (G.taylor (G.ψ ⟨x.1, x.2⟩)) := rfl

lemma hasBoundedCoeffs_fiberCoeff {f : MvPowerSeries (Fin n) P} {C : ℝ} (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.fiberCoeff hj f I) := ⟨C, fun J => by rw [coeff_fiberCoeff]; exact hf _⟩

lemma supNorm_fiberCoeff_le {f : MvPowerSeries (Fin n) P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (DeckTransformations.fiberCoeff hj f I) ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC fun J => by rw [coeff_fiberCoeff]; exact hf _

variable (η : L →ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hctr : IsContractingPolydisc ⊥ η Φ)
include hctr

lemma mem_fiberCoeffSubring (h : L) : Φ h ∈ fiberCoeffSubring hj (boundedSubring G) := fun I =>
  (G.O_eq _).2 (hasBoundedCoeffs_fiberCoeff hj (hctr.contr h) I)

variable (ξ : G.E →+* Q)
  (hξk : ∀ c : k, ξ (G.ψ (algebraMap P G.O (algebraMap k P c))) = algebraMap k Q c)

noncomputable def genericTaylorMap (hac : IsAlgClosed P) : L →ₐ[k] MvPowerSeries (Fin n) Q :=
  { toRingHom := (flattenRingHom hj (coeffTaylorMap G ξ)).comp (Φ.toRingHom.codRestrict (fiberCoeffSubring hj (boundedSubring G)) (mem_fiberCoeffSubring hj G η Φ hctr))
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
      show flattenRingHom hj (coeffTaylorMap G ξ) _ = _
      rw [h2, flattenRingHom_rename hj (coeffTaylorMap G ξ) hC, coeffTaylorMap_apply]
      show rename (baseEmbedding hj) (map ξ (G.taylor (G.ψ ⟨(C (algebraMap k P c) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hC⟩))) = _
      rw [h3, taylor_embedding_algebraMap hac, map_C, hξk, rename_C, MvPowerSeries.algebraMap_apply] }

lemma genericTaylorMap_apply (hac : IsAlgClosed P) (h : L) :
    genericTaylorMap hj G η Φ hctr ξ hξk hac h = flattenRingHom hj (coeffTaylorMap G ξ) ⟨Φ h, mem_fiberCoeffSubring hj G η Φ hctr h⟩ := rfl

lemma coeff_genericTaylorMap (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    coeff K (genericTaylorMap hj G η Φ hctr ξ hξk hac h) = ξ (coeff (baseExponent hj K)
      (G.taylor (G.ψ ⟨DeckTransformations.fiberCoeff hj (Φ h) (verticalExponent j K), mem_fiberCoeffSubring hj G η Φ hctr h (verticalExponent j K)⟩))) := by
  rw [genericTaylorMap_apply, flattenRingHom_apply, coeff_flatten, coeffTaylorMap_apply, coeff_map]; rfl

lemma genericTaylorMap_rename (hac : IsAlgClosed P) (h : L) (β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hβ : β ∈ G.O)
    (hh : Φ h = rename (baseEmbedding hj) β) :
    genericTaylorMap hj G η Φ hctr ξ hξk hac h = rename (baseEmbedding hj) (map ξ (G.taylor (G.ψ ⟨β, hβ⟩))) := by
  rw [genericTaylorMap_apply]
  have : (⟨Φ h, mem_fiberCoeffSubring hj G η Φ hctr h⟩ : fiberCoeffSubring hj (boundedSubring G)) =
      ⟨rename (baseEmbedding hj) β, rename_mem_fiberCoeffSubring hj (R := boundedSubring G) hβ⟩ := Subtype.ext hh
  rw [this, flattenRingHom_rename hj (coeffTaylorMap G ξ) hβ, coeffTaylorMap_apply]

variable (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
include hξ

lemma norm_coeff_genericTaylorMap_le (hac : IsAlgClosed P) (h : L) (K : Fin n →₀ ℕ) :
    ‖coeff K (genericTaylorMap hj G η Φ hctr ξ hξk hac h)‖ ≤ ‖η h‖ := by
  rw [coeff_genericTaylorMap, hξ]
  refine (G.norm_coeff_taylor_le _ _).trans ?_
  rw [G.iso]
  exact supNorm_fiberCoeff_le hj (norm_nonneg _) (hctr.contr h) _

lemma norm_constantCoeff_genericTaylorMap (hac : IsAlgClosed P) (h : L) :
    ‖constantCoeff (genericTaylorMap hj G η Φ hctr ξ hξk hac h)‖ = ‖η h‖ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_genericTaylorMap, hξ, baseExponent_zero, coeff_zero_eq_constantCoeff_apply,
    G.constantCoeff_taylor, G.iso]
  apply le_antisymm (supNorm_fiberCoeff_le hj (norm_nonneg _) (hctr.contr h) _)
  have h0 : coeff 0 (DeckTransformations.fiberCoeff hj (Φ h) (verticalExponent j 0)) = η h := by
    rw [coeff_fiberCoeff, verticalExponent_zero, show combineExponents hj (0 : Fin j →₀ ℕ) 0 = 0 by simp [combineExponents],
      coeff_zero_eq_constantCoeff_apply, hctr.const]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj (hctr.contr h) (verticalExponent j 0)) 0
  rw [h0] at this
  exact this

omit hξ in
lemma killCompl_formalPartialDeriv_mem_boundedSubalgebra (h : L) (c : Fin n) : killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h)) ∈ G.O := by
  refine (G.O_eq _).2 ⟨‖η h‖, fun J => ?_⟩
  rw [coeff_killCompl, coeff_formalPartialDeriv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)).trans
    (hctr.contr h _)

omit hξ in
lemma coeff_single_genericTaylorMap (hac : IsAlgClosed P) (h : L) (c : Fin n) :
    coeff (Finsupp.single c 1) (genericTaylorMap hj G η Φ hctr ξ hξk hac h) =
      ξ (G.ψ ⟨killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h)), killCompl_formalPartialDeriv_mem_boundedSubalgebra hj G η Φ hctr h c⟩) := by
  by_cases hc : (c : ℕ) < j
  · have hcb : c = Fin.castLE hj ⟨c, hc⟩ := rfl
    have hmem0 := mem_fiberCoeffSubring hj G η Φ hctr h 0
    have hpd : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (⟨c, hc⟩ : Fin j) (DeckTransformations.fiberCoeff hj (Φ h) 0) ∈ G.O := by
      rw [← fiberCoeff_formalPartialDeriv_base, fiberCoeff_zero_eq_killCompl, ← hcb]; exact killCompl_formalPartialDeriv_mem_boundedSubalgebra hj G η Φ hctr h c
    rw [genericTaylorMap_apply]
    conv_lhs => rw [hcb]
    rw [coeff_single_flattenRingHom_base, coeffTaylorMap_apply, coeff_map]
    erw [coeff_single_taylor_embedding hac G ⟨DeckTransformations.fiberCoeff hj (Φ h) 0, hmem0⟩ ⟨c, hc⟩ hpd]
    congr 2
    apply Subtype.ext
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (⟨c, hc⟩ : Fin j) (DeckTransformations.fiberCoeff hj (Φ h) 0) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h))
    rw [← fiberCoeff_formalPartialDeriv_base, fiberCoeff_zero_eq_killCompl, ← hcb]
  · set l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j := ⟨c, not_lt.1 hc⟩
    have hcl : c = l.1 := rfl
    rw [genericTaylorMap_apply]
    conv_lhs => rw [hcl]
    rw [coeff_single_flattenRingHom_frameIndex, coeffTaylorMap_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor]
    congr 2
    apply Subtype.ext
    show DeckTransformations.fiberCoeff hj (Φ h) (Finsupp.single l 1) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ h))
    rw [← fiberCoeff_formalPartialDeriv_frameIndex, fiberCoeff_zero_eq_killCompl]

noncomputable def linearTermMatrix (t' : Fin n → L) : Matrix (Fin n) (Fin n) G.O :=
  Matrix.of fun a c => ⟨killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Φ (t' a))), killCompl_formalPartialDeriv_mem_boundedSubalgebra hj G η Φ hctr (t' a) c⟩

omit hξ in
lemma jacobianAtOrigin_genericTaylorMap (hac : IsAlgClosed P) (t' : Fin n → L) :
    jacobianAtOrigin (fun a => genericTaylorMap hj G η Φ hctr ξ hξk hac (t' a)) = ξ (G.ψ (linearTermMatrix hj G η Φ hctr t').det) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a c
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, linearTermMatrix]
  exact coeff_single_genericTaylorMap hj G η Φ hctr ξ hξk hac (t' a) c

omit hξ in
lemma coe_det_linearTermMatrix (t' : Fin n → L) :
    ((linearTermMatrix hj G η Φ hctr t').det : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Φ (t' a)) := by
  have h1 : ((linearTermMatrix hj G η Φ hctr t').det : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = G.O.val (linearTermMatrix hj G η Φ hctr t').det := rfl
  rw [h1, AlgHom.map_det]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [AlgHom.map_det]
  rfl

lemma norm_jacobianAtOrigin_le_genericTaylorMap (hac : IsAlgClosed P) (t' : Fin n → L) :
    ‖jacobianAtOrigin (fun a => Φ (t' a))‖ ≤ ‖jacobianAtOrigin (fun a => genericTaylorMap hj G η Φ hctr ξ hξk hac (t' a))‖ := by
  rw [jacobianAtOrigin_genericTaylorMap, hξ, G.iso, coe_det_linearTermMatrix]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (killCompl (baseEmbedding hj) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Φ (t' a))) := by
    rw [← coe_det_linearTermMatrix hj G η Φ hctr t']; exact (G.O_eq _).1 (linearTermMatrix hj G η Φ hctr t').det.2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_jacobian] at this
  exact this

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
