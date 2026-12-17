import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussTuple
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionNorms
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isometricEmbeddingExtendsToGauss : IsometricEmbeddingExtendsToGauss k := by
  intro K K' _ _ _ _ Ω _ _ _ _ s η η' i v c P L u hP hL hV hE hc hG
  have hφ : Function.Injective (MvPolynomial.eval₂Hom (P : K →+* Ω) u) := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    by_contra hp
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hp
    have h := le_norm_eval₂_of_isGaussTuple hc hL hG p d
    have hpos : 0 < ‖P (p.coeff d)‖ * ∏ a, c a ^ d a :=
      mul_pos (norm_pos_iff.2 ((map_ne_zero P).2 hd)) (Finset.prod_pos fun a _ => pow_pos (hc a) _)
    have h0 : MvPolynomial.eval₂ (P : K →+* Ω) u p = 0 := hp0
    rw [h0, norm_zero] at h
    linarith
  have hA : ∀ r : MvPolynomial (Fin s) K, MvPolynomial.eval₂ (i : K →+* K') v r ∈ η'.R := fun r =>
    hE.2.1.1 (eval₂_mem_adjoin (S := i '' (η.R : Set K) ∪ Set.range v)
      (fun f => Or.inl ⟨f, by simp [hP.1], rfl⟩) (fun a => Or.inr ⟨a, rfl⟩) r)
  have hR' : η'.R = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, rfl⟩ := exists_eq_eval₂_div_of_isPureTranscendentalBy hV z
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hq
    have hpos : 0 < η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      refine lt_of_lt_of_le (mul_pos ?_ (Finset.prod_pos fun a _ => pow_pos (hc a) _)) (le_toFun_eval₂_of_isGaussExtension hP.1 hE q d)
      rw [← hP.2]
      exact norm_pos_iff.2 ((map_ne_zero P).2 hd)
    have hU : IsUnitIn η'.R (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      by_contra h
      exact hpos.ne' ((η'.supp _ (hA q)).2 h)
    rw [div_eq_mul_inv]
    exact mul_mem (hA p) hU.2.2
  obtain ⟨G, hGψ⟩ := exists_ringHom_comp_eq_of_forall_eq_div (MvPolynomial.eval₂Hom (i : K →+* K') v)
    (MvPolynomial.eval₂Hom (P : K →+* Ω) u) (eval₂Hom_injective_of_isPureTranscendentalBy hV) hφ (exists_eq_eval₂_div_of_isPureTranscendentalBy hV)
  have hG' : ∀ p, G (MvPolynomial.eval₂ (i : K →+* K') v p) = MvPolynomial.eval₂ (P : K →+* Ω) u p := hGψ
  have hk : ∀ x : k, G (algebraMap k K' x) = algebraMap k Ω x := by
    intro x
    have h1 : algebraMap k K' x = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.C (algebraMap k K x)) := by
      simp
    rw [h1, hG']
    simp
  let P' : K' →ₐ[k] Ω := { G with commutes' := hk }
  have hPi : ∀ f, P' (i f) = P f := fun f => by
    have h1 : i f = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.C f) := by simp
    show G (i f) = P f
    rw [h1, hG']
    simp
  have hPv : ∀ a, P' (v a) = u a := fun a => by
    have h1 : v a = MvPolynomial.eval₂ (i : K →+* K') v (MvPolynomial.X a) := by simp
    show G (v a) = u a
    rw [h1, hG']
    simp
  refine ⟨P', ⟨hR', ?_⟩, ?_, hPi, hPv⟩
  · intro z
    obtain ⟨p, q, rfl⟩ := exists_eq_eval₂_div_of_isPureTranscendentalBy hV z
    show ‖G _‖ = _
    rw [map_div₀, hG', hG', norm_div]
    rcases eq_or_ne q 0 with rfl | hq
    · simp [toFun_zero]
    have hq' : MvPolynomial.eval₂ (i : K →+* K') v q ≠ 0 := by
      have := (map_ne_zero_iff _ (eval₂Hom_injective_of_isPureTranscendentalBy hV)).2 hq
      simpa using this
    have hφq : MvPolynomial.eval₂ (P : K →+* Ω) u q ≠ 0 := by
      have := (map_ne_zero_iff _ hφ).2 hq
      simpa using this
    have hmul : η'.v (MvPolynomial.eval₂ (i : K →+* K') v p / MvPolynomial.eval₂ (i : K →+* K') v q) *
        η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) = η'.v (MvPolynomial.eval₂ (i : K →+* K') v p) := by
      rw [← toFun_mul_of_support_eq_top η' hR', div_mul_cancel₀ _ hq']
    have hqpos : 0 < η'.v (MvPolynomial.eval₂ (i : K →+* K') v q) := by
      rw [← norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG q]
      exact norm_pos_iff.2 hφq
    rw [norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG p, norm_eval₂_eq_toFun_eval₂ hc hP hR' hL hE hG q, eq_comm, eq_div_iff hqpos.ne']
    exact hmul
  · intro z
    constructor
    · intro hz
      have hle : adjoinTuple L u ≤ P'.fieldRange := by
        refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
        · obtain ⟨f, rfl⟩ := (hL x).1 hx
          exact AlgHom.mem_fieldRange.2 ⟨i f, hPi f⟩
        · rintro _ ⟨a, rfl⟩
          exact AlgHom.mem_fieldRange.2 ⟨v a, hPv a⟩
      exact AlgHom.mem_fieldRange.1 (hle hz)
    · rintro ⟨f, rfl⟩
      have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ (adjoinTuple L u).comap P' := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
        · show P' (i f) ∈ adjoinTuple L u
          rw [hPi]
          exact (le_sup_left : L ≤ adjoinTuple L u) ((hL _).2 ⟨f, rfl⟩)
        · show P' (v a) ∈ adjoinTuple L u
          rw [hPv]
          exact (le_sup_right : IntermediateField.adjoin k (Set.range u) ≤ adjoinTuple L u)
            (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      rw [hV.2] at hle
      exact hle IntermediateField.mem_top

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
