import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GroundIntegersPullback
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem rename_castSucc_map_subtype (U₀ : MvPolynomial (Fin n) v'.integer) :
    rename Fin.castSucc (map v'.integer.subtype U₀) = map v'.integer.subtype (rename Fin.castSucc U₀) :=
  (map_rename _ _ _).symm

theorem coe_eval_groundToIntegers (α : Fin n → groundIntegers k v')
    (U₀ : MvPolynomial (Fin n) v'.integer) :
    ((eval (fun j => groundToIntegers (α j)) U₀ : v'.integer) : K) =
      eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀) := by
  change v'.integer.subtype (eval₂ (RingHom.id _) _ U₀) = _
  rw [eval₂_comp_left, eval_map, RingHom.comp_id]
  rfl

theorem exists_isHenselianFunction_transformedPoint_eq (hv : ∀ f, v f = v' f)
    (B : EvalOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hA1 : ∀ a ∈ A, v' a ≤ 1)
    (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1) (x : K)
    (hx : x ∈ Algebra.adjoin (groundIntegers k v') (A : Set K)) :
    v' x ≤ 1 ∧ x ∈ B.comapClosure ∧ ∃ G : (MvPolynomial (Fin 1) v'.integer →+* RealHahnSeriesField κ) → RealHahnSeriesField κ,
      ValuationAtlases.IsHenselianFunction (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) G ∧ ∀ (P : K →ₐ[k] RealHahnSeriesField κ) (s : Fin 1 → RealHahnSeriesField κ)
        (h : IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (paramPoint (fun i => (α i : k)) (s 0))),
        B.transformedPoint h x = G (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint P v'.integer) s) := by
  have hU := rename_castSucc_map_subtype U₀
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨g, hg, hW⟩ := hA a ha
    have hT := apply_pointWithInverse_mem_rangeClosure hv hU B.adm B.gauss hg
    have hMemComapClosure : a ∈ B.comapClosure := by
      change B.W₀ a ∈ B.admissibleSubring; rw [hW]; exact hT
    refine ⟨hA1 a ha, hMemComapClosure, _, isHenselianFunction_comp_pullbackHom α ui U₀ hui hg, fun P s h => ?_⟩
    rw [B.transformedPoint_of_mem_comapClosure h a hMemComapClosure]
    have e : (⟨B.W₀ a, hMemComapClosure⟩ : B.admissibleSubring) = ⟨_, hT⟩ := Subtype.ext hW
    rw [e, evalOnClosure_apply_eq hv hU B.adm B.gauss hg hT h, evalPoint_comp_pullbackHom α ui U₀ hui P s]
  | algebraMap r =>
    refine ⟨r.2, B.algebraMap_mem_comapClosure r, fun π => π (C (groundToIntegers r)), ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩,
      fun P s h => ?_⟩
    change B.transformedPoint h (algebraMap k K r) = _
    rw [AlgHom.commutes]
    simp [ValuationAtlases.evalPoint, restrictPoint_groundToIntegers]
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hxK, G, ⟨a, hG⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, G', ⟨b, hG'⟩, hyG⟩ := hy
    refine ⟨(v'.integer.add_mem hx1 hy1 :), add_mem hxK hyK, _,
      ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add hG hG'⟩, fun P s h => ?_⟩
    rw [map_add, hxG P s h, hyG P s h]
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hxK, G, ⟨a, hG⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, G', ⟨b, hG'⟩, hyG⟩ := hy
    refine ⟨(v'.integer.mul_mem hx1 hy1 :), mul_mem hxK hyK, _,
      ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_mul hG hG'⟩, fun P s h => ?_⟩
    rw [map_mul, hxG P s h, hyG P s h]

theorem exists_mul_mem_adjoin_groundIntegers {A : Set K} {x : K} (hx : x ∈ Algebra.adjoin k A) :
    ∃ d : k, d ≠ 0 ∧ algebraMap k K d * x ∈ Algebra.adjoin (groundIntegers k v') A := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin ha⟩
  | algebraMap r =>
    by_cases hr : r = 0
    · exact ⟨1, one_ne_zero, by rw [hr, map_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨r⁻¹, inv_ne_zero hr, by rw [← map_mul, inv_mul_cancel₀ hr, map_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨e, he, hey⟩ := hy
    rcases le_total (v' (algebraMap k K d)) (v' (algebraMap k K e)) with h | h
    · have hq : d * e⁻¹ ∈ groundIntegers k v' := by
        rw [mem_groundIntegers, map_mul, map_mul, map_inv₀, map_inv₀]
        exact mul_inv_le_one_of_le₀ h zero_le'
      refine ⟨d, hd, ?_⟩
      have e1 : algebraMap k K d * (x + y) =
          algebraMap k K d * x + algebraMap (groundIntegers k v') K ⟨_, hq⟩ * (algebraMap k K e * y) := by
        change _ = _ + algebraMap k K (d * e⁻¹) * _
        rw [map_mul, map_inv₀]
        have : algebraMap k K e ≠ 0 := (map_ne_zero _).2 he
        field_simp
      rw [e1]
      exact add_mem hdx (mul_mem (Subalgebra.algebraMap_mem _ _) hey)
    · have hq : e * d⁻¹ ∈ groundIntegers k v' := by
        rw [mem_groundIntegers, map_mul, map_mul, map_inv₀, map_inv₀]
        exact mul_inv_le_one_of_le₀ h zero_le'
      refine ⟨e, he, ?_⟩
      have e1 : algebraMap k K e * (x + y) =
          algebraMap (groundIntegers k v') K ⟨_, hq⟩ * (algebraMap k K d * x) + algebraMap k K e * y := by
        change _ = algebraMap k K (e * d⁻¹) * _ + _
        rw [map_mul, map_inv₀]
        have : algebraMap k K d ≠ 0 := (map_ne_zero _).2 hd
        field_simp
      rw [e1]
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hdx) hey
  | mul x y _ _ hx hy =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨e, he, hey⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    have e1 : algebraMap k K (d * e) * (x * y) = (algebraMap k K d * x) * (algebraMap k K e * y) := by
      rw [map_mul]; ring
    rw [e1]; exact mul_mem hdx hey

theorem exists_eq_div_of_generatesByIntegral {A : Finset K} (hG : GeneratesByIntegral v' k A) (z : K) :
    ∃ a ∈ Algebra.adjoin (groundIntegers k v') (A : Set K), ∃ b ∈ Algebra.adjoin (groundIntegers k v') (A : Set K), b ≠ 0 ∧ z = a / b := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hG.2 z
  obtain ⟨d, hd, hda⟩ := exists_mul_mem_adjoin_groundIntegers (v' := v') ha
  obtain ⟨e, he, heb⟩ := exists_mul_mem_adjoin_groundIntegers (v' := v') hb
  have hd' : algebraMap k K d ≠ 0 := (map_ne_zero _).2 hd
  have he' : algebraMap k K e ≠ 0 := (map_ne_zero _).2 he
  rcases le_total (v' (algebraMap k K d)) (v' (algebraMap k K e)) with h | h
  · have hq : d * e⁻¹ ∈ groundIntegers k v' := by
      rw [mem_groundIntegers, map_mul, map_mul, map_inv₀, map_inv₀]
      exact mul_inv_le_one_of_le₀ h zero_le'
    refine ⟨algebraMap k K d * a, hda, algebraMap (groundIntegers k v') K ⟨_, hq⟩ * (algebraMap k K e * b),
      mul_mem (Subalgebra.algebraMap_mem _ _) heb, ?_, ?_⟩
    · change algebraMap k K (d * e⁻¹) * _ ≠ 0
      exact mul_ne_zero ((map_ne_zero _).2 (mul_ne_zero hd (inv_ne_zero he))) (mul_ne_zero he' hb0)
    · change _ = _ / (algebraMap k K (d * e⁻¹) * _)
      rw [map_mul, map_inv₀]; field_simp
  · have hq : e * d⁻¹ ∈ groundIntegers k v' := by
      rw [mem_groundIntegers, map_mul, map_mul, map_inv₀, map_inv₀]
      exact mul_inv_le_one_of_le₀ h zero_le'
    refine ⟨algebraMap (groundIntegers k v') K ⟨_, hq⟩ * (algebraMap k K d * a),
      mul_mem (Subalgebra.algebraMap_mem _ _) hda, algebraMap k K e * b, heb, mul_ne_zero he' hb0, ?_⟩
    change _ = (algebraMap k K (e * d⁻¹) * _) / _
    rw [map_mul, map_inv₀]; field_simp

theorem norm_transformedPoint_sub_le (B : EvalOnClosure.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀)))
    {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin (n + 1) → RealHahnSeriesField κ}
    (h : IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) Q c) {x : K} (hx : x ∈ B.comapClosure) :
    ‖B.transformedPoint h x - Q x‖ ≤ ‖B.W₀ x - B.P₀ x‖ := by
  rw [B.transformedPoint_of_mem_comapClosure h x hx, ← evalOnClosure_point B.adm B.gauss h x, ← map_sub]
  exact norm_evalOnClosure_le B.adm B.gauss h _

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint
