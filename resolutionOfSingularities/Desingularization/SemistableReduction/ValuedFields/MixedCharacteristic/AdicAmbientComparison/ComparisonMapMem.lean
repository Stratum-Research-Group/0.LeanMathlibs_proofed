import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.Defs
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CloseRootsAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationClosure
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open scoped NNReal
open Polynomial
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_closure {A : Type*} [CommRing A] (f g : A →+* Ω) (hfg : ∀ a, Closure w (f a) (g a)) (P : Polynomial A)
    {a b : Ω} (hab : Closure w a b) : Closure w ((P.map f).eval a) ((P.map g).eval b) := by
  rw [eval_map, eval_map, eval₂_eq_sum_range, eval₂_eq_sum_range]
  exact Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness.sum_mem _ _ _ (fun i _ => closeness_mul (hfg _) (closeness_pow hab i))

theorem apply_mem : IsometricValuationRingHomMem.{u} := by
  intro k _ Ω _ _ w hH Lf LL' KK Cf θf Gf hStd hKK φ hφn hφc hφt hθ₀
  obtain ⟨hmonic, hGc, hGθ, hG', hR⟩ := hStd
  obtain ⟨θ₀, hθ₀K, hθ₀⟩ := hθ₀
  let ψ : valuationRing w Lf →ₐ[LocalUniformization.valuationRing k w] Ω := (valuationRing w LL').val.comp φ
  have hψ : ∀ x, ψ x = (φ x : Ω) := fun _ => rfl
  let S₀ : Subalgebra (LocalUniformization.valuationRing k w) (valuationRing w Lf) := (KK.toSubalgebra.restrictScalars (LocalUniformization.valuationRing k w)).comap ψ
  have hS₀ : ∀ x, x ∈ S₀ ↔ (φ x : Ω) ∈ KK := fun _ => Iff.rfl
  have hdiv : ∀ x y z : valuationRing w Lf, z * y = x → y ≠ 0 → x ∈ S₀ → y ∈ S₀ → z ∈ S₀ := by
    intro x y z hzy hy hx hy'
    have h0 : ψ y ≠ 0 := by
      intro h
      have h1 := hφn y
      rw [← hψ, h, map_zero] at h1
      exact hy (Subtype.ext ((map_eq_zero w).1 h1.symm))
    have h1 : ψ z = ψ x / ψ y := by rw [← hzy, map_mul, mul_div_cancel_right₀ _ h0]
    rw [hS₀, ← hψ, h1]
    exact KK.div_mem hx hy'
  let S : Subalgebra (LocalUniformization.valuationRing k w) Ω := S₀.map (valuationRing w Lf).val
  have hS : ∀ x : valuationRing w Lf, (x : Ω) ∈ S → x ∈ S₀ := by
    rintro x ⟨x', hx', h⟩
    have : x' = x := Subtype.ext h
    rwa [← this]
  have hSmk : ∀ x : valuationRing w Lf, x ∈ S₀ → (x : Ω) ∈ S := fun x hx => ⟨x, hx, rfl⟩
  have hRV : ∀ f ∈ Cf.R, f ∈ valuationRing w Lf := fun f hf => ⟨Cf.mem_field hf, Cf.le_one hf⟩
  have hx : ∀ i, Cf.x i ∈ S := fun i =>
    hSmk ⟨Cf.x i, hRV _ (Cf.x_mem i).1⟩ (hφt (Sum.inl i) _ rfl)
  have hy : ∀ j, Cf.y j ∈ S := fun j => by
    have h1 : (1 + Cf.y j) ∈ S :=
      hSmk ⟨1 + Cf.y j, hRV _ (add_mem (one_mem _) (Cf.y_mem j).1)⟩ (hφt (Sum.inr (Sum.inl j)) _ rfl)
    have := S.sub_mem h1 S.one_mem
    rwa [add_sub_cancel_left] at this
  have hW : ∀ l, Cf.W l ∈ S := fun l =>
    hSmk ⟨Cf.W l, hRV _ (Cf.W_mem l)⟩ (hφt (Sum.inr (Sum.inr l)) _ rfl)
  have ht : ∀ i, Cf.parameter i ∈ S := by
    rintro (i | i | i)
    exacts [hx i, hy i, hW i]
  have hx0 : Cf.x0 ∈ S := by
    have hprodR : ∏ i, Cf.x i ∈ Cf.R := _root_.prod_mem fun i _ => (Cf.x_mem i).1
    refine hSmk ⟨Cf.x0, hRV _ Cf.x0_mem.1⟩ (hdiv (algebraMap (LocalUniformization.valuationRing k w) _ ⟨Cf.π, Cf.pi_lt.le⟩)
      ⟨∏ i, Cf.x i, hRV _ hprodR⟩ _ (Subtype.ext Cf.prod_eq) ?_ (S₀.algebraMap_mem _)
      (hS _ (show ∏ i, Cf.x i ∈ S from _root_.prod_mem fun i _ => hx i)))
    intro h
    have h1 : ∏ i, Cf.x i = 0 := congrArg (fun z : valuationRing w Lf => (z : Ω)) h
    exact Finset.prod_ne_zero_iff.2 (fun i _ => Cf.valIndep.1 i) h1
  have hB0 : Cf.base ≤ S := Algebra.adjoin_le (Set.insert_subset hx0 (Set.range_subset_iff.2 ht))
  have hθR : θf ∈ Cf.R := by
    have : θf ∈ (Cf.R : Set Ω) := by
      rw [hR]
      exact ⟨θf, (le_sup_right : Algebra.adjoin (LocalUniformization.valuationRing k w) {θf} ≤ _) (Algebra.subset_adjoin rfl), 1,
        one_mem _, map_one w, by simp⟩
    exact this
  have hSV : ∀ f ∈ S, f ∈ valuationRing w Lf := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  obtain ⟨G', hG'map⟩ := (mem_lifts Gf).1 ((lifts_iff_coeff_lifts (f := (valuationRing w Lf).val.toRingHom) Gf).2
    fun n => ⟨⟨_, hSV _ (hB0 (hGc n))⟩, rfl⟩)
  have hcoefS : ∀ n, G'.coeff n ∈ S₀ := fun n => hS _ (by
    have : ((G'.coeff n : valuationRing w Lf) : Ω) = Gf.coeff n := by rw [← hG'map, coeff_map]; rfl
    rw [this]; exact hB0 (hGc n))
  have hcl : ∀ a : valuationRing w Lf, Closure w ((valuationRing w Lf).val.toRingHom a) (ψ.toRingHom a) := fun a => ⟨a.2.2, hφc a⟩
  set F : Polynomial Ω := G'.map ψ.toRingHom with hF
  have hFc : ∀ n, F.coeff n ∈ KK ∧ w (F.coeff n) ≤ 1 := fun n => by
    rw [hF, coeff_map]
    exact ⟨hcoefS n, (φ (G'.coeff n)).2.2⟩
  have hθf1 : w θf ≤ 1 := Cf.le_one hθR
  have hev : ∀ b, Closure w θf b → w (F.eval b) < 1 ∧ w ((derivative F).eval b) = 1 := by
    intro b hb
    have h1 := eval_closure _ _ hcl G' hb
    rw [hG'map, hGθ] at h1
    have h1' := h1.2
    rw [sub_zero] at h1'
    have h2 := eval_closure _ _ hcl (derivative G') hb
    rw [← derivative_map, ← derivative_map, hG'map] at h2
    refine ⟨h1', ?_⟩
    have e : (derivative F).eval b = ((derivative F).eval b - (derivative Gf).eval θf) +
        (derivative Gf).eval θf := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hG']; exact h2.2), hG']
  have hcl0 : Closure w θf θ₀ := ⟨hθf1, hθ₀⟩
  obtain ⟨h01, h02⟩ := hev θ₀ hcl0
  obtain ⟨θ₁, hθ₁h, hθ₁0, hθ₁c, -⟩ := hH.1 KK F θ₀
    (fun i => ⟨Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.self_subset_henselization w KK (hFc i).1, (hFc i).2⟩)
    (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.self_subset_henselization w KK hθ₀K) (closeness_le_one hcl0) (by rw [h02, one_pow]; exact h01)
  rw [h02] at hθ₁c
  have hθ₁K : θ₁ ∈ KK := hKK θ₁ hθ₁h.2
  have hcl1 : Closure w θf θ₁ := ⟨hθf1, by
    have : θ₁ - θf = (θ₁ - θ₀) + (θ₀ - θf) := by ring
    rw [this]; exact w.map_add_lt hθ₁c hθ₀⟩
  have hψθ : F.eval (ψ ⟨θf, hRV _ hθR⟩) = 0 := by
    have h1 : G'.eval (⟨θf, hRV _ hθR⟩ : valuationRing w Lf) = 0 := by
      apply Subtype.ext
      have e := Polynomial.eval₂_at_apply (p := G') (valuationRing w Lf).val.toRingHom (⟨θf, hRV _ hθR⟩ : valuationRing w Lf)
      rw [← eval_map, hG'map] at e
      exact e.symm.trans hGθ
    have h2 := Polynomial.eval₂_at_apply (p := G') ψ.toRingHom (⟨θf, hRV _ hθR⟩ : valuationRing w Lf)
    rw [← eval_map, h1, map_zero] at h2
    exact h2
  have hθeq : ψ ⟨θf, hRV _ hθR⟩ = θ₁ := by
    refine hH.2 F θ₁ _ (fun i => (hFc i).2) (closeness_le_one hcl1) hθ₁0 hψθ ?_
    rw [(hev θ₁ hcl1).2]
    have : ψ ⟨θf, hRV _ hθR⟩ - θ₁ = (ψ ⟨θf, hRV _ hθR⟩ - θf) - (θ₁ - θf) := by ring
    rw [this]
    exact w.map_sub_lt (hφc _) hcl1.2
  have hθS : θf ∈ S := hSmk ⟨θf, hRV _ hθR⟩ (by rw [hS₀, ← hψ, hθeq]; exact hθ₁K)
  have hBθ : Cf.base ⊔ Algebra.adjoin (LocalUniformization.valuationRing k w) {θf} ≤ S :=
    sup_le hB0 (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθS))
  have hquot : ∀ g ∈ S, ∀ h ∈ S, h ≠ 0 → ∀ x : valuationRing w Lf, (x : Ω) = g / h → x ∈ S₀ := by
    intro g hg h hh h0 x hx
    refine hdiv ⟨g, hSV g hg⟩ ⟨h, hSV h hh⟩ x (Subtype.ext ?_) (fun e => h0 (congrArg Subtype.val e))
      (hS _ hg) (hS _ hh)
    change (x : Ω) * h = g
    rw [hx, div_mul_cancel₀ _ h0]
  have hRS : ∀ f (hf : f ∈ Cf.R), f ∈ S := by
    intro f hf
    have hf' : f ∈ (Cf.R : Set Ω) := hf
    rw [hR] at hf'
    obtain ⟨g, hg, h, hh, h1, e⟩ := hf'
    exact hSmk ⟨f, hRV f hf⟩ (hquot g (hBθ hg) h (hBθ hh)
      (fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1) _ e)
  intro x
  obtain ⟨g, hg, h, hh, h0, e⟩ := Cf.exists_div x.2.1
  exact hquot g (hRS g hg) h (hRS h hh) h0 x e

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
