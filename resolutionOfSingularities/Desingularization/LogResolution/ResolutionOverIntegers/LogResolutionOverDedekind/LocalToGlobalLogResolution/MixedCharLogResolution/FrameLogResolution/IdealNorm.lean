import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormFunctionBounds
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_le_idealNorm {X : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {T : Subalgebra k K} (hT : T ∈ X)
    (hcT : w.IsCentredAt T) (huniq : ∀ R ∈ X, w.IsCentredAt R → R = T) (hJT : J T ⊆ T) {f : K} (hf : f ∈ J T) :
    w.v f ≤ idealNorm X J w := by
  refine le_csSup ⟨1, ?_⟩ ⟨T, hT, hcT, f, hf, rfl⟩
  rintro t ⟨R, hR, hcR, g, hg, rfl⟩
  obtain rfl := huniq R hR hcR
  exact (hcT.2 g (hJT hg)).1

theorem idealNorm_le {X : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {T : Subalgebra k K}
    (huniq : ∀ R ∈ X, w.IsCentredAt R → R = T) {c : ℝ} (hc0 : 0 ≤ c) (h : ∀ f ∈ J T, w.v f ≤ c) :
    idealNorm X J w ≤ c := by
  refine Real.sSup_le ?_ hc0
  rintro t ⟨R, hR, hcR, g, hg, rfl⟩
  obtain rfl := huniq R hR hcR
  exact h g hg

theorem idealNorm_nonneg (X : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K) : 0 ≤ idealNorm X J w := by
  refine Real.sSup_nonneg ?_
  rintro t ⟨R, -, -, g, -, rfl⟩
  exact w.nonneg g

theorem dominates_refl (T : Subalgebra k K) : Dominates T T := ⟨le_rfl, fun _ h => h⟩

theorem idealNorm_le_exp_mul_of_pullback_add_eq {X : PointSpace k K} {π a b : IdealSheaf k K} {w : LocalSeminorm k K} (hw : w.R = ⊤)
    (hL : idealNorm X π w = Real.exp (-1)) {T : Subalgebra k K} (hT : T ∈ X) (hcT : w.IsCentredAt T)
    (huniq : ∀ R ∈ X, w.IsCentredAt R → R = T) (hbT : b T ⊆ T) (hπT : π T ⊆ T) {r n : ℕ} (hr : 0 < r)
    (hlev : pullback X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow π n))) T = pullback X (idealMul (idealPow b r) (idealPow π n)) T) :
    idealNorm X a w ≤ Real.exp (-((n : ℝ) / r)) * idealNorm X b w := by
  set B := idealNorm X b w
  set E := Real.exp (-((n : ℝ) / r))
  have hB0 : 0 ≤ B := idealNorm_nonneg X b w
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hbB : ∀ x ∈ Submodule.span T (b T), w.v x ≤ B :=
    toFun_le_of_mem_span w hw hcT hB0 (fun x hx => toFun_le_idealNorm hT hcT huniq hbT hx)
  have hπP : ∀ x ∈ Submodule.span T (π T), w.v x ≤ Real.exp (-1) :=
    toFun_le_of_mem_span w hw hcT (Real.exp_pos _).le (fun x hx => hL ▸ toFun_le_idealNorm hT hcT huniq hπT hx)
  have hprod : ∀ x ∈ idealMul (idealPow b r) (idealPow π n) T, w.v x ≤ B ^ r * Real.exp (-1) ^ n := by
    intro x hx
    refine toFun_le_of_mem_span w hw hcT (mul_nonneg (pow_nonneg hB0 r) (pow_nonneg (Real.exp_pos _).le n)) ?_ x hx
    rintro y ⟨a', ha', b', hb', rfl⟩
    rw [w.mul _ (mem_point_of_eq_top w hw _) _ (mem_point_of_eq_top w hw _)]
    exact mul_le_mul (toFun_le_pow_of_mem_pow w hw hcT hB0 hbB r a' ha')
      (toFun_le_pow_of_mem_pow w hw hcT (Real.exp_pos _).le hπP n b' hb') (w.nonneg _) (pow_nonneg hB0 r)
  have hpull : ∀ x ∈ pullback X (idealMul (idealPow b r) (idealPow π n)) T, w.v x ≤ B ^ r * Real.exp (-1) ^ n := by
    intro x hx
    refine toFun_le_of_mem_span w hw hcT (mul_nonneg (pow_nonneg hB0 r) (pow_nonneg (Real.exp_pos _).le n)) ?_ x hx
    rintro y ⟨R, hR, hd, hy⟩
    obtain rfl := huniq R hR (TorsorLogResolution.TorusFrameDescent.isCentredAt_of_dominates hcT hd)
    exact hprod y hy
  have hEr : (E * B) ^ r = B ^ r * Real.exp (-1) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm]
    congr 2
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  refine idealNorm_le huniq (mul_nonneg hE0 hB0) (fun f hf => ?_)
  have hfr : f ^ r ∈ pullback X (idealAdd (idealPow a r) (idealMul (idealPow b r) (idealPow π n))) T := by
    refine Submodule.subset_span ⟨T, hT, dominates_refl T, Submodule.subset_span (Or.inl ?_)⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) r
  rw [hlev] at hfr
  have h1 := hpull _ hfr
  rw [toFun_pow w hw, ← hEr] at h1
  exact le_of_pow_le_pow_left₀ hr.ne' (mul_nonneg hE0 hB0) h1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IdealNormBounds
