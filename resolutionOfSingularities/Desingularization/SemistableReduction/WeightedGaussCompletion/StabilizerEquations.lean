import Desingularization.SemistableReduction.WeightedGaussCompletion.LinearSubstitution

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

theorem exists_polynomials_defining_stabilizer {K : Type u} [Field K] {m : ℕ} (J : Set (MvPolynomial (Fin m) K)) (hJ : BoundedTotalDegree J) :
    ∃ (r : ℕ) (P : Fin r → MvPolynomial (Fin m × Fin m) K),
      (∀ A : Matrix (Fin m) (Fin m) K, StabilizesSpan (RingHom.id K) J A →
        ∀ i, eval (fun z => A z.1 z.2) (P i) = 0) ∧
      ∀ (E : Type u) [Field E] (φ : K →+* E) (τ : Matrix (Fin m) (Fin m) E), IsUnitriangular τ →
        (∀ i, eval₂ φ (fun z => τ z.1 z.2) (P i) = 0) →
          (spanMap φ J).map (linearSubst τ).toLinearMap = spanMap φ J := by
  obtain ⟨n, hn⟩ := hJ
  set V : Submodule K (MvPolynomial (Fin m) K) := Submodule.span K J with hVdef
  have hVle : V ≤ restrictTotalDegree (Fin m) K n :=
    Submodule.span_le.2 fun G hG => (mem_restrictTotalDegree _ _ _).2 (hn G hG)
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le hVle
  set r0 := Module.finrank K V
  let b := Module.finBasis K V
  let G : Fin r0 → MvPolynomial (Fin m) K := fun t => (b t : MvPolynomial (Fin m) K)
  obtain ⟨g, hg⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let proj := V.subtype ∘ₗ g
  have hproj_mem : ∀ x, proj x ∈ V := fun x => (g x).2
  have hproj_id : ∀ x ∈ V, proj x = x := fun x hx => by
    show ((g (V.subtype ⟨x, hx⟩)) : MvPolynomial (Fin m) K) = x
    rw [← LinearMap.comp_apply, hg]; rfl
  have hrep : ∀ v ∈ V, ∃ c : Fin r0 → K, v = ∑ t, c t • G t := by
    intro v hv
    refine ⟨b.repr ⟨v, hv⟩, ?_⟩
    have := congrArg (fun x : V => (x : MvPolynomial (Fin m) K)) (b.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let pr : (Fin m →₀ ℕ) → MvPolynomial (Fin m) K := fun γ => proj (monomial γ 1)
  let Y : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) K) := Matrix.of fun a l => X (a, l)
  let W : Fin r0 → MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin m) K) :=
    fun s => linearSubst Y (map C (G s))
  let B : Fin r0 → Finset (Fin m →₀ ℕ) :=
    fun s => (W s).support ∪ (W s).support.biUnion (fun γ => (pr γ).support)
  let ι := Σ s : Fin r0, (B s)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => coeffSubProjection C (W (e.symm i).1) pr (e.symm i).2, ?_, ?_⟩
  · intro A hA i
    let ψ : MvPolynomial (Fin m × Fin m) K →+* K := eval₂Hom (RingHom.id K) (fun z => A z.1 z.2)
    show ψ (coeffSubProjection C (W (e.symm i).1) pr ((e.symm i).2 : Fin m →₀ ℕ)) = 0
    apply coeffSubProjection_eq_zero_of_map_eq_sum
    have hψC : ψ.comp C = RingHom.id K := eval₂Hom_comp_C _ _
    have hY : Y.map ψ = A := by ext a l; simp [Y, ψ]
    set s := (e.symm i).1
    have hw : map ψ (W s) = linearSubst A (G s) := by
      simp only [W]; rw [map_linearSubst, map_map, hψC, hY, map_id]
    have hext : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.spanMap (RingHom.id K) J = V := by
      show Submodule.span K (⇑(map (RingHom.id K)) '' J) = Submodule.span K J
      congr 1; ext x; simp [map_id]
    have hwV : linearSubst A (G s) ∈ V := by
      have := hA.2 (G s) (by rw [hext]; exact (b s).2)
      rwa [hext] at this
    have hsum := map_eq_sum_monomial_coeff (W s) ψ
    rw [hw] at hsum
    rw [hψC, hw]
    simp only [map_id]
    calc linearSubst A (G s) = proj (linearSubst A (G s)) := (hproj_id _ hwV).symm
      _ = proj (∑ γ ∈ (W s).support, monomial γ ((linearSubst A (G s)).coeff γ)) := by rw [← hsum]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [show monomial γ ((linearSubst A (G s)).coeff γ) = (linearSubst A (G s)).coeff γ • monomial γ (1 : K) by
          rw [smul_monomial, smul_eq_mul, mul_one], _root_.map_smul]
  · intro E _ φ τ hτ hP
    let ψ : MvPolynomial (Fin m × Fin m) K →+* E := eval₂Hom φ (fun z => τ z.1 z.2)
    have hψC : ψ.comp C = φ := eval₂Hom_comp_C _ _
    have hY : Y.map ψ = τ := by ext a l; simp [Y, ψ]
    have hmapV : ∀ v ∈ V, map φ v ∈ spanMap φ J := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have hmaprep : ∀ v ∈ V, ∃ c : Fin r0 → K, map φ v = ∑ t, φ (c t) • map φ (G t) := by
      intro v hv
      obtain ⟨c, rfl⟩ := hrep v hv
      exact ⟨c, by simp only [map_sum, map_smul]⟩
    have hstab : ∀ s, linearSubst τ (map φ (G s)) ∈ spanMap φ J := by
      intro s
      have hQ : ∀ β ∈ B s, ψ (coeffSubProjection C (W s) pr β) = 0 := by
        intro β hβ
        have := hP (e ⟨s, ⟨β, hβ⟩⟩)
        beta_reduce at this
        rw [e.symm_apply_apply] at this
        exact this
      have h1 := map_eq_sum_of_coeffSubProjection_eq_zero C (W s) pr ψ hQ
      have hw : map ψ (W s) = linearSubst τ (map φ (G s)) := by
        simp only [W]; rw [map_linearSubst, map_map, hψC, hY]
      rw [hw, hψC] at h1
      rw [h1]
      exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (hmapV _ (hproj_mem _))
    let U := Submodule.span E (Set.range fun t => map φ (G t))
    have : FiniteDimensional E U := FiniteDimensional.span_of_finite E (Set.finite_range _)
    have hle : spanMap φ J ≤ U := by
      apply Submodule.span_le.2
      rintro _ ⟨G', hG', rfl⟩
      obtain ⟨c, hc⟩ := hmaprep G' (Submodule.subset_span hG')
      rw [SetLike.mem_coe, hc]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have : FiniteDimensional E (spanMap φ J) := Submodule.finiteDimensional_of_le hle
    have hle2 : (spanMap φ J).map (linearSubst τ).toLinearMap ≤ spanMap φ J := by
      apply Submodule.map_le_iff_le_comap.2
      apply Submodule.span_le.2
      rintro _ ⟨G', hG', rfl⟩
      obtain ⟨c, hc⟩ := hmaprep G' (Submodule.subset_span hG')
      show linearSubst τ (map φ G') ∈ spanMap φ J
      rw [hc, map_sum]
      exact Submodule.sum_mem _ fun t _ => by rw [_root_.map_smul]; exact Submodule.smul_mem _ _ (hstab t)
    have hinj : Function.Injective (linearSubst τ).toLinearMap := linearSubst_injective_of_isUnitriangular hτ
    have hfin : Module.finrank E ((spanMap φ J).map (linearSubst τ).toLinearMap) = Module.finrank E (spanMap φ J) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (spanMap φ J))).symm
    exact Submodule.eq_of_le_of_finrank_eq hle2 hfin

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
