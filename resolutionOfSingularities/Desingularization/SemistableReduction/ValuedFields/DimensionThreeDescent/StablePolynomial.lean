import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PadicSubstitution
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

theorem exists_stable_polynomial {K : Type u} [Field K] {m : ℕ} (J : Set (MvPolynomial (Fin m) K)) (hJ : BoundedDegree J) :
    ∃ (r : ℕ) (P : Fin r → MvPolynomial (Fin m × Fin m) K),
      (∀ A : Matrix (Fin m) (Fin m) K, Stabilizer (RingHom.id K) J A →
        ∀ i, eval (fun z => A z.1 z.2) (P i) = 0) ∧
      ∀ (E : Type u) [Field E] (φ : K →+* E) (τ : Matrix (Fin m) (Fin m) E), IsUpperTriangular τ →
        (∀ i, eval₂ φ (fun z => τ z.1 z.2) (P i) = 0) →
          (extension φ J).map (substitution τ).toLinearMap = extension φ J := by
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
    fun s => substitution Y (map C (G s))
  let B : Fin r0 → Finset (Fin m →₀ ℕ) :=
    fun s => (W s).support ∪ (W s).support.biUnion (fun γ => (pr γ).support)
  let ι := Σ s : Fin r0, (B s)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => padicField C (W (e.symm i).1) pr (e.symm i).2, ?_, ?_⟩
  · intro A hA i
    let ψ : MvPolynomial (Fin m × Fin m) K →+* K := eval₂Hom (RingHom.id K) (fun z => A z.1 z.2)
    show ψ (padicField C (W (e.symm i).1) pr ((e.symm i).2 : Fin m →₀ ℕ)) = 0
    apply exists_lift_of_bounded
    have hψC : ψ.comp C = RingHom.id K := eval₂Hom_comp_C _ _
    have hY : Y.map ψ = A := by ext a l; simp [Y, ψ]
    set s := (e.symm i).1
    have hw : map ψ (W s) = substitution A (G s) := by
      simp only [W]; rw [map_substitution, map_map, hψC, hY, map_id]
    have hext : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.extension (RingHom.id K) J = V := by
      show Submodule.span K (⇑(map (RingHom.id K)) '' J) = Submodule.span K J
      congr 1; ext x; simp [map_id]
    have hwV : substitution A (G s) ∈ V := by
      have := hA.2 (G s) (by rw [hext]; exact (b s).2)
      rwa [hext] at this
    have hsum := sum_support_map (W s) ψ
    rw [hw] at hsum
    rw [hψC, hw]
    simp only [map_id]
    calc substitution A (G s) = proj (substitution A (G s)) := (hproj_id _ hwV).symm
      _ = proj (∑ γ ∈ (W s).support, monomial γ ((substitution A (G s)).coeff γ)) := by rw [← hsum]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [show monomial γ ((substitution A (G s)).coeff γ) = (substitution A (G s)).coeff γ • monomial γ (1 : K) by
          rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  · intro E _ φ τ hτ hP
    let ψ : MvPolynomial (Fin m × Fin m) K →+* E := eval₂Hom φ (fun z => τ z.1 z.2)
    have hψC : ψ.comp C = φ := eval₂Hom_comp_C _ _
    have hY : Y.map ψ = τ := by ext a l; simp [Y, ψ]
    have hmapV : ∀ v ∈ V, map φ v ∈ extension φ J := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [tensorMap_smul]; exact Submodule.smul_mem _ _ hx
    have hmaprep : ∀ v ∈ V, ∃ c : Fin r0 → K, map φ v = ∑ t, φ (c t) • map φ (G t) := by
      intro v hv
      obtain ⟨c, rfl⟩ := hrep v hv
      exact ⟨c, by simp only [map_sum, tensorMap_smul]⟩
    have hstab : ∀ s, substitution τ (map φ (G s)) ∈ extension φ J := by
      intro s
      have hQ : ∀ β ∈ B s, ψ (padicField C (W s) pr β) = 0 := by
        intro β hβ
        have := hP (e ⟨s, ⟨β, hβ⟩⟩)
        beta_reduce at this
        rw [e.symm_apply_apply] at this
        exact this
      have h1 := exists_lift_of_norm_lt C (W s) pr ψ hQ
      have hw : map ψ (W s) = substitution τ (map φ (G s)) := by
        simp only [W]; rw [map_substitution, map_map, hψC, hY]
      rw [hw, hψC] at h1
      rw [h1]
      exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (hmapV _ (hproj_mem _))
    let U := Submodule.span E (Set.range fun t => map φ (G t))
    have : FiniteDimensional E U := FiniteDimensional.span_of_finite E (Set.finite_range _)
    have hle : extension φ J ≤ U := by
      apply Submodule.span_le.2
      rintro _ ⟨G', hG', rfl⟩
      obtain ⟨c, hc⟩ := hmaprep G' (Submodule.subset_span hG')
      rw [SetLike.mem_coe, hc]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have : FiniteDimensional E (extension φ J) := Submodule.finiteDimensional_of_le hle
    have hle2 : (extension φ J).map (substitution τ).toLinearMap ≤ extension φ J := by
      apply Submodule.map_le_iff_le_comap.2
      apply Submodule.span_le.2
      rintro _ ⟨G', hG', rfl⟩
      obtain ⟨c, hc⟩ := hmaprep G' (Submodule.subset_span hG')
      show substitution τ (map φ G') ∈ extension φ J
      rw [hc, map_sum]
      exact Submodule.sum_mem _ fun t _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hstab t)
    have hinj : Function.Injective (substitution τ).toLinearMap := substitution_injective hτ
    have hfin : Module.finrank E ((extension φ J).map (substitution τ).toLinearMap) = Module.finrank E (extension φ J) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (extension φ J))).symm
    exact Submodule.eq_of_le_of_finrank_eq hle2 hfin

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
