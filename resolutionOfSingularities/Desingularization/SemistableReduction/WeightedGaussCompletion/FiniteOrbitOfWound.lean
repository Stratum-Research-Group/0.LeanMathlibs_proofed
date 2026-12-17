import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.AdditivePolynomials.ReductionSetup
import Desingularization.SemistableReduction.WeightedGaussCompletion.StabilizedSpan
import Desingularization.SemistableReduction.WeightedGaussCompletion.Homogenization
import Desingularization.SemistableReduction.WeightedGaussCompletion.UltrafilterRelations
import Desingularization.SemistableReduction.WeightedGaussCompletion.StabilizerEquations
import Desingularization.SemistableReduction.WeightedGaussCompletion.CoordinatePolynomial
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open TensorProduct MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

set_option maxHeartbeats 1600000 in
theorem finite_orbit_of_isWound {p : ℕ} [Fact p.Prime] (hUnitriangularNormLeOne : UnitriangularNormLeOneOfWound.{u} p) (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (κ L : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field L] [Algebra κ L]
    (k₁ : IntermediateField κ L) (N m j : ℕ) (u : Fin j → k₁) (w : Fin N → L) (x : Fin m → L)
    (J : Set (MvPolynomial (Fin m) k₁)) (Γ : Subgroup (L ≃ₐ[κ] L)) (hu : IsPBasis p u) (hJ : BoundedTotalDegree J)
    (hW : IsWound J) (hwi : LinearIndependent κ w) (hxi : LinearIndependent k₁ x)
    (hxw : ∀ a, x a ∈ IntermediateField.adjoin k₁ (Set.range w))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin k₁ (Set.range x)) (w i))
    (hΓ : ∀ g ∈ Γ, (∀ y ∈ k₁, g y = y) ∧
      (∀ i, g (w i) - w i ∈ Submodule.span κ (w '' {i' | i' < i})) ∧
      ∃ A : Matrix (Fin m) (Fin m) k₁, StabilizesSpan (RingHom.id k₁) J A ∧ ∀ a, g (x a) = ∑ l, A a l • x l)
    (i0 : Fin N) : {y | ∃ g ∈ Γ, y = g (w i0)}.Finite := by
  classical
  by_contra hinf
  have hGex : ∀ g : Γ, ∃ G : Fin N → Fin N → κ, ∀ i, (g : L ≃ₐ[κ] L) (w i) = ∑ l, G i l • w l := by
    intro g
    have : ∀ i, ∃ c : Fin N → κ, ∑ l, c l • w l = (g : L ≃ₐ[κ] L) (w i) := by
      intro i
      rw [← Submodule.mem_span_range_iff_exists_fun]
      have h1 := (hΓ g g.2).2.1 i
      have h2 : Submodule.span κ (w '' {i' | i' < i}) ≤ Submodule.span κ (Set.range w) :=
        Submodule.span_mono (Set.image_subset_range _ _)
      have h3 : w i ∈ Submodule.span κ (Set.range w) := Submodule.subset_span ⟨i, rfl⟩
      have := Submodule.add_mem _ (h2 h1) h3
      rwa [sub_add_cancel] at this
    choose c hc using this
    exact ⟨c, fun i => (hc i).symm⟩
  choose Gm hGm using hGex
  have hinf' : (Set.range fun g : Γ => ∑ l, Gm g i0 l • w l).Infinite := by
    intro hfin
    apply hinf
    refine hfin.subset ?_
    rintro y ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, (hGm ⟨g, hg⟩ i0).symm⟩
  obtain ⟨l0, hl0⟩ := exists_infinite_range_coeff_of_infinite_range_sum w Gm i0 hinf'
  obtain ⟨U, hU⟩ := exists_ultrafilter_eventually_notMem_finset (fun g => Gm g i0 l0) hl0
  choose Am hAstab hAx using fun g : Γ => (hΓ g g.2).2.2
  have hfix : ∀ (g : Γ) (c : k₁), (g : L ≃ₐ[κ] L) (c : L) = c := fun g c => (hΓ g g.2).1 c c.2
  set Gz : Γ → Fin N × Fin N → κ := fun g z => Gm g z.1 z.2 with hGz
  set WZ : Fin N → MvPolynomial (Fin N × Fin N) L := fun i => ∑ l, X (i, l) * C (w l) with hWZdef
  set evZ : Γ → MvPolynomial (Fin N × Fin N) L →+* L :=
    fun g => eval (fun z => algebraMap κ L (Gz g z)) with hevZ
  have hWZ : ∀ g i, evZ g (WZ i) = (g : L ≃ₐ[κ] L) (w i) := by
    intro g i
    simp only [hevZ, hWZdef, map_sum, map_mul, eval_X, eval_C, hGm g i, Algebra.smul_def, hGz]
  have hpush : ∀ (g : Γ) (P : MvPolynomial (Fin N) k₁),
      evZ g (aeval WZ P) = (g : L ≃ₐ[κ] L) (aeval w P) := by
    intro g P
    have e1 : evZ g (aeval WZ P) = eval₂ (algebraMap k₁ L) (fun i => evZ g (WZ i)) P := by
      rw [aeval_def, MvPolynomial.eval₂_comp_left]
      congr 1
      apply RingHom.ext; intro c
      show eval _ (algebraMap k₁ (MvPolynomial (Fin N × Fin N) L) c) = algebraMap k₁ L c
      rw [MvPolynomial.algebraMap_apply, eval_C]
    have e2 : (g : L ≃ₐ[κ] L) (aeval w P) =
        eval₂ (algebraMap k₁ L) (fun i => (g : L ≃ₐ[κ] L) (w i)) P := by
      rw [aeval_def]
      have := MvPolynomial.eval₂_comp_left ((g : L ≃ₐ[κ] L) : L →+* L) (algebraMap k₁ L) w P
      rw [RingHom.coe_coe] at this
      rw [this]
      congr 1
      ext c; exact hfix g c
    rw [e1, e2]; simp only [hWZ]
  choose Pp Qp hQ hPQ using fun a => exists_mul_aeval_eq_aeval_of_mem_adjoin w (x a) (hxw a)
  set Qh : Fin m → Fin m → MvPolynomial (Fin N × Fin N) L := fun a l => aeval WZ (Qp a) * C (x l)
    with hQhdef
  set Ph : Fin m → MvPolynomial (Fin N × Fin N) L := fun a => aeval WZ (Pp a) with hPhdef
  have h1 : ∀ a (g : Γ), ∑ l, Am g a l • evZ g (Qh a l) = evZ g (Ph a) := by
    intro a g
    simp only [hQhdef, hPhdef, map_mul, hpush]
    simp only [show ∀ y : L, evZ g (C y) = y from fun y => eval_C y]
    rw [← hPQ a, map_mul, hAx g a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, mul_comm (x l)]
  have h2 : ∀ a (g : Γ), LinearIndependent k₁ (fun l => evZ g (Qh a l)) := by
    intro a g
    have hgQ : (g : L ≃ₐ[κ] L) (aeval w (Qp a)) ≠ 0 :=
      (map_ne_zero_iff _ (g : L ≃ₐ[κ] L).injective).mpr (hQ a)
    have : (fun l => evZ g (Qh a l)) =
        (LinearMap.mulLeft k₁ ((g : L ≃ₐ[κ] L) (aeval w (Qp a)))) ∘ x := by
      funext l
      simp only [hQhdef, map_mul, hpush, Function.comp_apply, LinearMap.mulLeft_apply]
      rw [show evZ g (C (x l)) = x l from eval_C _]
    rw [this]
    exact hxi.map' _ (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hgQ))
  choose dR aR hdR haR using fun a =>
    exists_eventually_mul_eval_eq_of_linearIndependent U Gz (Qh a) (Ph a) (fun g l => Am g a l) (h1 a) (h2 a)
  set mapK : MvPolynomial (Fin N × Fin N) k₁ →+* MvPolynomial (Fin N × Fin N) L :=
    MvPolynomial.map (algebraMap k₁ L) with hmapKdef
  set Gk : Γ → Fin N × Fin N → k₁ := fun g z => algebraMap κ k₁ (Gz g z) with hGkdef
  have hmapK : ∀ g P, evZ g (mapK P) = algebraMap k₁ L (eval (Gk g) P) := by
    intro g P
    show eval _ (MvPolynomial.map (algebraMap k₁ L) P) = _
    rw [eval_map]
    have := MvPolynomial.eval₂_comp_left (algebraMap k₁ L) (RingHom.id k₁) (Gk g) P
    show _ = algebraMap k₁ L (eval₂ (RingHom.id k₁) (Gk g) P)
    rw [this]
    congr 1
  set ddk : MvPolynomial (Fin N × Fin N) k₁ := ∏ a, dR a with hddk
  set aak : Fin m × Fin m → MvPolynomial (Fin N × Fin N) k₁ :=
    fun i => aR i.1 i.2 * ∏ a' ∈ Finset.univ.erase i.1, dR a' with haak
  set Av : Γ → Fin m × Fin m → L := fun g i => algebraMap k₁ L (Am g i.1 i.2) with hAvdef
  have hdd : ∀ᶠ g in (U : Filter Γ), evZ g (mapK ddk) ≠ 0 := by
    filter_upwards [Filter.eventually_all.mpr hdR] with g hg
    rw [hmapK, hddk, map_prod]
    exact (map_ne_zero_iff _ (algebraMap k₁ L).injective).mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hg a)
  have hAv : ∀ᶠ g in (U : Filter Γ), ∀ i, Av g i * evZ g (mapK ddk) = evZ g (mapK (aak i)) := by
    filter_upwards [Filter.eventually_all.mpr haR] with g hg i
    rw [hmapK, hmapK, hAvdef]
    dsimp only
    rw [← map_mul]
    congr 1
    rw [hddk, haak]
    dsimp only
    rw [map_prod, map_mul, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun a => eval (Gk g) (dR a)) (Finset.mem_univ i.1),
      ← mul_assoc, hg i.1 i.2]
  obtain ⟨M, _, _, _, ⟨P⟩⟩ := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.exists_isAlgClosed_residueFieldEmbeddingData hA κ
  letI : Algebra κ M := P.i.toAlgebra
  have hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M := ⟨fun c hc => by
      show ‖P.i c‖₊ = 1
      exact NNReal.coe_injective (by rw [coe_nnnorm]; exact P.triv c hc),
    fun y hy => by
      obtain ⟨c, hc⟩ := P.res y (by exact_mod_cast hy)
      refine ⟨c, ?_⟩
      show ‖y - P.i c‖₊ < 1
      exact_mod_cast hc⟩
  haveI : IsDomain (M ⊗[κ] k₁) := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.isDomain_tensorProduct hR k₁
  haveI : IsDomain (M ⊗[κ] L) := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.isDomain_tensorProduct hR L
  have hs : ∀ f : Polynomial κ, f ≠ 0 → f.eval₂ (algebraMap κ M) P.s⁻¹ ≠ 0 :=
    eval₂_inv_ne_zero_of_forall_eval₂_ne_zero P.i P.s P.s_tr
  have hs1 : 1 < ‖P.s⁻¹‖ := by
    rw [norm_inv, P.s_norm, ← Real.exp_neg, neg_neg]; have := Real.add_one_le_exp (1 : ℝ); linarith
  obtain ⟨G', hG'0, hEd, hT⟩ := exists_genericPoint_of_ultrafilter hR P.s⁻¹ hs U Gz (i0, l0) hU (mapK ddk) hdd
  set Ev : MvPolynomial (Fin N × Fin N) L →+* Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR := eval₂Hom (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) (fun z => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (G' z))
    with hEvdef
  set Ek : MvPolynomial (Fin N × Fin N) k₁ →+* Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR := eval₂Hom (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) (fun z => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (G' z))
    with hEkdef
  have hι : ∀ P, fractionFieldMap hR k₁.val (Ek P) = Ev (mapK P) := by
    have : (fractionFieldMap hR k₁.val).comp Ek = Ev.comp mapK := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [hEkdef, hEvdef, hmapKdef, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom,
          eval₂_C, map_C, fractionFieldMap_rightEmbedding]
        rfl
      · intro z
        simp only [hEkdef, hEvdef, hmapKdef, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom,
          eval₂_X, map_X, fractionFieldMap_leftEmbedding]
    intro P; exact congrArg (fun φ => φ P) this
  set A'k : Matrix (Fin m) (Fin m) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR) := fun a l => Ek (aak (a, l)) / Ek ddk with hA'kdef
  have hA'L : ∀ i : Fin m × Fin m,
      fractionFieldMap hR k₁.val (A'k i.1 i.2) = Ev (mapK (aak i)) / Ev (mapK ddk) := by
    intro i; simp only [hA'kdef, map_div₀, hι]
  have rT : ∀ F : MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin N × Fin N) L),
      (∀ᶠ g in (U : Filter Γ), eval₂ (evZ g) (Av g) F = 0) →
        eval₂ Ev (fun i => fractionFieldMap hR k₁.val (A'k i.1 i.2)) F = 0 := by
    intro F hF
    have := eval₂_div_eq_zero_of_eventually_eval₂_eq_zero U evZ Ev hT (mapK ddk) hEd (fun i => mapK (aak i)) Av hAv F hF
    simpa only [hA'L] using this
  have hιinj : Function.Injective (fractionFieldMap hR k₁.val) := (fractionFieldMap hR k₁.val).injective
  have hUT : IsUnitriangular A'k := by
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have hF : ∀ᶠ g in (U : Filter Γ), eval₂ (evZ g) (Av g) (X (a, a) - 1) = 0 :=
        Filter.Eventually.of_forall fun g => by
          rw [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero]
          show algebraMap k₁ L (Am g a a) = 1
          rw [(hAstab g).1.1 a, map_one]
      have := rT _ hF
      rw [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
      dsimp only at this
      exact hιinj (by rw [this, map_one])
    · have hF : ∀ᶠ g in (U : Filter Γ), eval₂ (evZ g) (Av g) (X (a, l)) = 0 :=
        Filter.Eventually.of_forall fun g => by
          rw [eval₂_X]
          show algebraMap k₁ L (Am g a l) = 0
          rw [(hAstab g).1.2 a l hal, map_zero]
      have := rT _ hF
      rw [eval₂_X] at this
      dsimp only at this
      exact hιinj (by rw [this, map_zero])
  set Φg : Γ → MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin N × Fin N) L) →+* L :=
    fun g => eval₂Hom (evZ g) (Av g) with hΦgdef
  set ΦT : MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin N × Fin N) L) →+* Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR :=
    eval₂Hom Ev (fun i => fractionFieldMap hR k₁.val (A'k i.1 i.2)) with hΦTdef
  set ψC : k₁ →+* MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin N × Fin N) L) :=
    (C : MvPolynomial (Fin N × Fin N) L →+* _).comp ((C : L →+* _).comp (algebraMap k₁ L)) with hψC
  have hΦgψ : ∀ g, (Φg g).comp ψC = algebraMap k₁ L := by
    intro g; apply RingHom.ext; intro c
    simp only [hΦgdef, hψC, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_C]
    exact eval_C _
  have hΦTψ : ΦT.comp ψC = (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp (algebraMap k₁ L) := by
    apply RingHom.ext; intro c
    simp only [hΦTdef, hψC, hEvdef, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_C]
  have hrT : ∀ F, (∀ᶠ g in (U : Filter Γ), Φg g F = 0) → ΦT F = 0 := fun F hF => rT F hF
  set ψ1 : k₁ →+* MvPolynomial (Fin N × Fin N) L := (C : L →+* _).comp (algebraMap k₁ L) with hψ1
  have hevψ1 : ∀ g, (evZ g).comp ψ1 = algebraMap k₁ L := by
    intro g; apply RingHom.ext; intro c
    simp only [hψ1, RingHom.coe_comp, Function.comp_apply]
    exact eval_C _
  have hEvψ1 : Ev.comp ψ1 = (fractionFieldMap hR k₁.val).comp (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) := by
    apply RingHom.ext; intro c
    simp only [hψ1, hEvdef, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_C, fractionFieldMap_rightEmbedding]
    rfl
  obtain ⟨r, Ps, hPs1, hPs2⟩ := exists_polynomials_defining_stabilizer J hJ
  have hst : (spanMap (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) J).map (linearSubst A'k).toLinearMap = spanMap (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) J := by
    apply hPs2 (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField k₁ hR) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) A'k hUT
    intro t
    have h := hrT (MvPolynomial.map ψ1 (Ps t)) (Filter.Eventually.of_forall fun g => by
      simp only [hΦgdef, coe_eval₂Hom, eval₂_map, hevψ1 g]
      have := MvPolynomial.eval₂_comp_left (algebraMap k₁ L) (RingHom.id k₁)
        (fun z : Fin m × Fin m => Am g z.1 z.2) (Ps t)
      rw [RingHom.comp_id] at this
      show eval₂ (algebraMap k₁ L) ((algebraMap k₁ L) ∘ fun z : Fin m × Fin m => Am g z.1 z.2) (Ps t) = 0
      rw [← this]
      have h0 := hPs1 (Am g) (hAstab g) t
      rw [show eval₂ (RingHom.id k₁) (fun z : Fin m × Fin m => Am g z.1 z.2) (Ps t) = 0 from h0, map_zero])
    simp only [hΦTdef, coe_eval₂Hom, eval₂_map, hEvψ1] at h
    have e : fractionFieldMap hR k₁.val (eval₂ (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR) (fun i : Fin m × Fin m => A'k i.1 i.2) (Ps t)) =
        eval₂ ((fractionFieldMap hR k₁.val).comp (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR)) (fun i => fractionFieldMap hR k₁.val (A'k i.1 i.2)) (Ps t) :=
      MvPolynomial.eval₂_comp_left _ _ _ _
    rw [← e] at h
    exact hιinj (by rw [h, map_zero])
  have hgev : ∀ (g : Γ) (R : MvPolynomial (Fin m) k₁), (g : L ≃ₐ[κ] L) (aeval x R) =
      eval₂ (algebraMap k₁ L) (fun a => (g : L ≃ₐ[κ] L) (x a)) R := by
    intro g R
    rw [aeval_def]
    have := MvPolynomial.eval₂_comp_left ((g : L ≃ₐ[κ] L) : L →+* L) (algebraMap k₁ L) x R
    rw [RingHom.coe_coe] at this
    rw [this]
    congr 1
    apply RingHom.ext; intro c; exact hfix g c
  set Fv : Fin m → MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin N × Fin N) L) :=
    fun a => ∑ l, X (a, l) * C (C (x l)) with hFv
  set FR : MvPolynomial (Fin m) k₁ → MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin N × Fin N) L) :=
    fun R => eval₂ ψC Fv R with hFR
  have hΦgFv : ∀ g a, Φg g (Fv a) = (g : L ≃ₐ[κ] L) (x a) := by
    intro g a
    simp only [hΦgdef, hFv, map_sum, map_mul, coe_eval₂Hom, eval₂_X, eval₂_C, hAvdef]
    rw [hAx g a]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact eval_C _
  have hΦgFR : ∀ g R, Φg g (FR R) = (g : L ≃ₐ[κ] L) (aeval x R) := by
    intro g R
    simp only [hFR]
    rw [MvPolynomial.eval₂_comp_left, hΦgψ g, hgev]
    congr 1
    funext a; exact hΦgFv g a
  set yv : Fin m → Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField L hR := fun a => ∑ l, fractionFieldMap hR k₁.val (A'k a l) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (x l) with hyv
  have hΦTFv : ∀ a, ΦT (Fv a) = yv a := by
    intro a
    simp only [hΦTdef, hFv, hyv, map_sum, map_mul, coe_eval₂Hom, eval₂_X, eval₂_C, hEvdef]
  have hΦTFR : ∀ R, ΦT (FR R) = eval₂ ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp (algebraMap k₁ L)) yv R := by
    intro R
    simp only [hFR]
    rw [MvPolynomial.eval₂_comp_left, hΦTψ]
    congr 1
    funext a; exact hΦTFv a
  have hrel : ∀ R : MvPolynomial (Fin m) k₁, aeval x R = 0 →
      eval₂ ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp k₁.val.toRingHom) yv R = 0 := by
    intro R hR0
    have := hrT (FR R) (Filter.Eventually.of_forall fun g => by rw [hΦgFR, hR0, map_zero])
    rw [hΦTFR] at this
    exact this
  obtain ⟨n, f, hfn, hfs⟩ := exists_polynomial_relation_of_isAlgebraic_adjoin x (w i0) (halg i0)
  have hW' : ∑ k ∈ Finset.range (n + 1),
      eval₂ ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR).comp k₁.val.toRingHom) yv (f k) * Ev (WZ i0) ^ k = 0 := by
    have := hrT (∑ k ∈ Finset.range (n + 1), FR (f k) * C (WZ i0) ^ k)
      (Filter.Eventually.of_forall fun g => by
        rw [map_sum]
        simp only [map_mul, map_pow, hΦgFR]
        have hC : Φg g (C (WZ i0)) = (g : L ≃ₐ[κ] L) (w i0) := by
          simp only [hΦgdef, coe_eval₂Hom, eval₂_C]; exact hWZ g i0
        rw [hC]
        simp only [← map_pow, ← map_mul, ← map_sum, hfs, map_zero])
    rw [ΦT.map_finsetSum] at this
    simp only [map_mul, map_pow, hΦTFR] at this
    have hC : ΦT (C (WZ i0)) = Ev (WZ i0) := by simp only [hΦTdef, coe_eval₂Hom, eval₂_C]
    rw [hC] at this
    exact this
  have hbound := norm_le_one_of_root_of_stabilized_span hR k₁ hUnitriangularNormLeOne P.vals u J hu hJ hW x A'k hUT hst hrel n f hfn (Ev (WZ i0)) hW'
  have hEvW : Ev (WZ i0) = ∑ l, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.leftToGaussField hR (G' (i0, l)) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR (w l) := by
    simp only [hEvdef, hWZdef, map_sum, map_mul, coe_eval₂Hom, eval₂_X, eval₂_C]
    try exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h1 := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_le_norm_sum_of_linearIndependent hR w hwi (fun l => G' (i0, l)) l0
  rw [← hEvW, hG'0] at h1
  linarith

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
