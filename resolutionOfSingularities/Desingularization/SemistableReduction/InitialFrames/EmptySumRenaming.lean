import Desingularization.SemistableReduction.OrthonormalFrames.LayerFieldData
import Desingularization.SemistableReduction.OrthonormalFrames.RestrictedPowerSeriesBounds
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TowerLayers
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames.RestrictedSeries

section
variable {E : Type u} [NormedField E] {p : ℕ} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ]

theorem orthogonalPBasis_comp_equiv (e : τ ≃ σ) {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (u ∘ e) := by
  let A : (τ → Fin p) ≃ (σ → Fin p) := e.arrowCongr (Equiv.refl _)
  have hA : ∀ I' m, A I' m = I' (e.symm m) := fun I' m => rfl
  have hmon : ∀ I' : τ → Fin p, ∏ m', (u ∘ e) m' ^ (I' m' : ℕ) = ∏ m, u m ^ ((A I') m : ℕ) := by
    intro I'
    exact Fintype.prod_equiv e _ _ (fun m' => by
      simp only [Function.comp_apply, hA, Equiv.symm_apply_apply])
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := h.1 x
    refine ⟨fun I' => a (A I'), ?_⟩
    rw [ha]
    exact (Fintype.sum_equiv A _ _ (fun I' => by rw [hmon])).symm
  · obtain ⟨h1, h2⟩ := h.2 (fun I => a (A.symm I)) (A J)
    refine ⟨?_, fun m' => h2 (e m')⟩
    have hs : ∑ I', (∏ m', (u ∘ e) m' ^ (I' m' : ℕ)) * a I' ^ p =
        ∑ I, (∏ m, u m ^ (I m : ℕ)) * a (A.symm I) ^ p :=
      Fintype.sum_equiv A _ _ (fun I' => by rw [hmon, Equiv.symm_apply_apply])
    rw [hs]
    simpa using h1
end

section
variable {k : Type u} [Field k] {F Pp Q : Type u} [Field F] [Algebra k F] [NormedField Pp] [Algebra k Pp]
  [NormedField Q] [Algebra k Q] {σ : Type}

noncomputable def mapCoeffsAlgHom (φ : Pp →ₐ[k] Q) : MvPowerSeries σ Pp →ₐ[k] MvPowerSeries σ Q :=
  { MvPowerSeries.map (φ : Pp →+* Q) with
    commutes' := fun c => by
      change MvPowerSeries.map (φ : Pp →+* Q) (algebraMap k (MvPowerSeries σ Pp) c) = _
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      exact congrArg C (φ.commutes c) }

lemma mapCoeffsAlgHom_apply (φ : Pp →ₐ[k] Q) (f : MvPowerSeries σ Pp) :
    mapCoeffsAlgHom φ f = MvPowerSeries.map (φ : Pp →+* Q) f := rfl

theorem isTangentSystem_comp_of_isometry {p : ℕ} {η : F →ₐ[k] Pp} {Φ : F →ₐ[k] MvPowerSeries σ Pp} (h : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (φ : Pp →ₐ[k] Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (φ.comp η) ((mapCoeffsAlgHom φ).comp Φ) where
  const h' := by
    rw [AlgHom.comp_apply, mapCoeffsAlgHom_apply, constantCoeff_map, h.const]
    rfl
  contr h' I := by
    rw [AlgHom.comp_apply, mapCoeffsAlgHom_apply, coeff_map, AlgHom.comp_apply]
    have e1 := hφ (coeff I (Φ h'))
    have e2 := hφ (η h')
    change ‖φ (coeff I (Φ h'))‖ ≤ ‖φ (η h')‖
    rw [e1, e2]
    exact h.contr h' I
  gen N m c hc := by
    classical
    obtain ⟨r, hh, a, hb, hcoef⟩ := h.gen N m c hc
    refine ⟨r, hh, fun s => φ (a s), fun s => ?_, fun I hI => ?_⟩
    · rw [AlgHom.comp_apply, hφ, hφ]; exact hb s
    · have : (∑ s, φ (a s) • ((mapCoeffsAlgHom φ).comp Φ) (hh s)) =
          MvPowerSeries.map (φ : Pp →+* Q) (∑ s, a s • Φ (hh s)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [AlgHom.comp_apply, mapCoeffsAlgHom_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
        rfl
      rw [this, coeff_map, hcoef I hI, coeff_X, coeff_X]
      split_ifs <;> simp
end

section
theorem ringHom_ext_of_orthogonalPBasis {F R : Type u} [NormedField F] [Field R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {σ τ : Type} [Fintype σ] [DecidableEq σ] {u : σ → F} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (φ ψ : F →+* MvPowerSeries τ R) (h0 : ∀ x, constantCoeff (φ x) = constantCoeff (ψ x))
    (hum : ∀ m, φ (u m) = ψ (u m)) : φ = ψ := by
  have : CharP (MvPowerSeries τ R) p := charP_of_injective_algebraMap (algebraMap R _).injective p
  have claim : ∀ N (x : F), CoeffVanishOnBox (p ^ N) (φ x - ψ x) := by
    intro N
    induction N with
    | zero =>
      intro x I hI
      have hI0 : I = 0 := by
        ext m
        have := hI m
        simp only [pow_zero] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [hI0, coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hu.1 x
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply coeffVanishOnBox_sum
      intro I _
      have hprod : φ (∏ m, u m ^ (I m : ℕ)) = ψ (∏ m, u m ^ (I m : ℕ)) := by
        simp only [map_prod, map_pow, hum]
      rw [map_mul, map_mul, hprod, ← mul_sub, map_pow, map_pow, ← sub_pow_char]
      exact (ih (a I)).pow_char.mul_left _
  ext x : 1
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  exact sub_eq_zero.mp (eq_zero_of_forall_coeffVanishOnBox_pow hp1 (fun N => claim N x))
end

section
variable {R : Type u} [CommRing R] {n : ℕ}

def sumFinZeroEquiv (n : ℕ) : Fin n ⊕ Fin 0 ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin 0)

noncomputable def renameSumEmptyEquiv (R : Type u) [CommRing R] (n : ℕ) :
    MvPowerSeries (Fin n ⊕ Fin 0) R ≃ₐ[R] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R := renameEquiv R (sumFinZeroEquiv n)

lemma coeff_renameSumEmptyEquiv (f : MvPowerSeries (Fin n ⊕ Fin 0) R) (I : Fin n →₀ ℕ) :
    coeff I (renameSumEmptyEquiv R n f) = coeff (Finsupp.mapDomain Sum.inl I) f := by
  have hI : I = Finsupp.embDomain (sumFinZeroEquiv n).toEmbedding (Finsupp.mapDomain Sum.inl I) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have : ((sumFinZeroEquiv n).toEmbedding : Fin n ⊕ Fin 0 → Fin n) ∘ Sum.inl = id := by funext m; rfl
    rw [this, Finsupp.mapDomain_id]
  conv_lhs => rw [hI]
  exact coeff_embDomain_rename _ f _

lemma renameSumEmptyEquiv_symm_apply (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) : (renameSumEmptyEquiv R n).symm g = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) R)) g := by
  show rename (sumFinZeroEquiv n).symm g = _
  rw [rename_eq_subst]
  rfl

lemma renameSumEmptyEquiv_X_inl (m : Fin n) : renameSumEmptyEquiv R n (X (Sum.inl m)) = X m := by
  show rename (sumFinZeroEquiv n) (X (Sum.inl m)) = X m
  rw [rename_X]; rfl

lemma renameSumEmptyEquiv_C (a : R) : renameSumEmptyEquiv R n (C a) = C a := by
  show rename (sumFinZeroEquiv n) (C a) = C a
  rw [rename_C]

lemma constantCoeff_renameSumEmptyEquiv (f : MvPowerSeries (Fin n ⊕ Fin 0) R) : constantCoeff (renameSumEmptyEquiv R n f) = constantCoeff f := by
  show constantCoeff (rename (sumFinZeroEquiv n) f) = _
  rw [constantCoeff_rename]

end

end Desingularization.SemistableReduction.AffinoidFrames.TowerLayers
