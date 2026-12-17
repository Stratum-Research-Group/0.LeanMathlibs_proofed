import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.RestrictTaylorHom
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.BoundedPointExtension

theorem boundedPointIsConjugateHullPoint_of_hasTateFiniteness {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFT : HasTateFiniteness k p) (hRootOfMinpolyConjugate : MinpolyRootConjugate.{u} p) (hMT : MinpolyCoeffMemTate.{u}) (hMI : MinpolyCoeffMemTateDescent.{u} p)
    (hBoundedSeriesField : CompletedBoundedSeriesFieldExists.{u} p) : BoundedPointIsConjugateHullPoint k p := by
  intro K P _ _ _ _ _ η n n' j m T A hA E χ hχ hχK
  obtain ⟨hRring, hRb, hRK, hRAK, hRr⟩ :=
    restrictionIsometricRingHom_of_existsUniqueTaylorMap (k := k) (FiberSystems.existsUniqueTaylorMap (p := p)) K P η n n' j m T
  obtain ⟨D⟩ := hFT K P η n n' j m T E
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hac : IsAlgClosed E.Q := E.big.ac
  set i : P →+* E.Q := (E.i : P →+* E.Q) with hi_def
  have hi : ∀ x, ‖i x‖ = ‖x‖ := E.iso
  have hAc : IsClosed (A : Set P) := by rw [hA]; exact isClosed_closure
  have hKA : ∀ x ∈ T.K', x ∈ A := fun x hx => by
    show x ∈ (A : Set P); rw [hA]; exact subset_closure (Subring.subset_closure (Or.inl hx))
  set ψ := mapRestrictTaylorHom T E A hA (fun x y => (hRring x y).1) (fun x y => (hRring x y).2) hRK hRAK hRr
    with hψdef
  have hψ : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm ((ψ a : TateAlgebra m E.Q) : MvPowerSeries (Fin m) E.Q) = ‖(a : P)‖ := fun a => by
    rw [mapRestrictTaylorHom_coe, supNorm_map _ hi, (hRb _).2.2]; rfl
  have hψK : ∀ x (hx : x ∈ T.K'), ψ ⟨x, hKA x hx⟩ = algebraMap E.Q (TateAlgebra m E.Q) (i x) := by
    intro x hx; apply Subtype.ext
    rw [mapRestrictTaylorHom_coe, coe_algebraMap, hRK _ hx, map_C]; rfl
  set w : Fin m → P := fun l => (D.w l : P) with hw_def
  have hwA : ∀ l, w l ∈ A := fun l => by show _ ∈ (A : Set P); rw [hA]; exact D.w_mem l
  have hw : ∀ l, ‖w l‖ ≤ 1 := D.gauss.1
  have htau : basisSeries ψ hwA = fun l => map i (T.restrictTaylor (D.w l)) := rfl
  have hgE : ∀ (G : MvPolynomial (Fin m) E.Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G) :=
    fun G I => by rw [htau]; exact D.gaussE G I
  set b' : Fin D.s' → TateAlgebra m E.Q := fun j => ⟨D.b' j, (D.b'_mem j).1⟩ with hb'_def
  have hb' : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b' j : MvPowerSeries (Fin m) E.Q) ≤ 1 := fun j => (D.b'_mem j).2
  have hspanE : ∀ f : TateAlgebra m E.Q, ∃ c : Fin D.s' → TateAlgebra m E.Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) E.Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) E.Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b' j := by
    intro f
    obtain ⟨c, hc, hfc⟩ := D.spanE f f.2
    refine ⟨fun j => ⟨c j, (hc j).1⟩, fun j => (hc j).2, Subtype.ext ?_⟩
    refine hfc.trans ?_
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, coe_compHom, hb'_def, htau]
    rfl
  have hbA : ∀ j, D.b j ∈ A := fun j => by show _ ∈ (A : Set P); rw [hA]; exact (D.b_mem j).1
  have hb : ∀ j, ‖D.b j‖ ≤ 1 := fun j => (D.b_mem j).2
  have hspan : ∀ y ∈ A, ∃ c : Fin D.s → P, (∀ j, MemTateAlgebra T.K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * D.b j :=
    fun y hy => D.span y (by rw [← hA]; exact hy)
  have hcard : Cardinal.mk T.K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (s := (T.K' : Set P)) (t := (T.KK : Set P)) T.le₂)
      T.small.1
  have hK'onto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr; exact ⟨x, T.le₁ hx, hxr⟩
  have horth : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Fin.elim0 : Fin 0 → E.Q) := by
    refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => Fin.elim0 m⟩⟩
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
      refine ⟨fun _ => y, ?_⟩
      rw [Fintype.sum_unique]; simp [hy]
    · rw [Fintype.sum_unique, Finset.prod_of_isEmpty, one_mul, norm_pow]
      exact (congrArg (fun t => ‖a t‖ ^ p) (Subsingleton.elim _ _)).le
  obtain ⟨H, _, _, _, O, ζ, zz, hO, hζ, hz, hdense, -⟩ := hBoundedSeriesField E.Q (Fin m) (Fin 0) Fin.elim0 horth
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hG := isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE
  have hμ : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ (d : ℕ) (mk : ℕ → MvPowerSeries (Fin m) P),
      (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ T.K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧ mk d = 1 ∧
      ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * y ^ j = 0 := by
    intro y hyA hy1
    obtain ⟨mk, hmk, hev⟩ := exists_minpoly_coeff_eq_evalTsum_restricted i hi hO ζ hζ hKA ψ hψ hψK hwA hMT hMI hac E.big.sph E.big.onto
      T.sph hcard T.small.2 hAc hw D.b hbA hspan hgE b' hb' hspanE ⟨y, hyA⟩ hy1
    have hint := isIntegral_of_isAlgebraic _ (isAlgebraic_evalMapRestrictTaylorHom i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw D.b hbA hspan ⟨y, hyA⟩)
    refine ⟨_, mk, hmk, ?_, sum_evalTsum_mul_pow_eq_zero i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw ⟨y, hyA⟩ mk hmk hev⟩
    refine eq_one_of_evalTsum_map_eq_one (hO := hO) (ζ := ζ) (hζ := hζ) (ψ := ψ) (hwA := hwA) ((carrierEmbedding hO ζ).comp i) hG
      (fun x => ⟨i x, rfl⟩) (fun x => by rw [RingHom.comp_apply, norm_carrierEmbedding hO ζ hζ, hi])
      (hmk _).1 ?_
    rw [hev, (minpoly.monic hint).coeff_natDegree]; rfl
  set ω : Fin m → E.Q := fun l => χ ⟨w l, hwA l⟩ with hω_def
  have hω : ∀ l, ‖ω l‖ ≤ 1 := fun l => (hχ _).trans (hw l)
  obtain ⟨y₀, hy₀A, hy₀1, hsep⟩ :=
    exists_mem_unitBall_separating_boundedPoints i T.K' A hAc hKA hK'onto w hwA hw D.b hbA hb hspan hμ ω
  set y₀' : A := ⟨y₀, hy₀A⟩ with hy₀'
  obtain ⟨mk, hmk, hev⟩ := exists_minpoly_coeff_eq_evalTsum_restricted i hi hO ζ hζ hKA ψ hψ hψK hwA hMT hMI hac E.big.sph E.big.onto
    T.sph hcard T.small.2 hAc hw D.b hbA hspan hgE b' hb' hspanE y₀' hy₀1
  have hrelP := sum_evalTsum_mul_pow_eq_zero i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw y₀' mk hmk hev
  have hmemE : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) ∈ A := fun j =>
    evalTsum_mem_of_isClosed hAc hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)
  have hχe : ∀ j, χ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmemE j⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk j)) := by
    intro j
    rw [map_evalTsum_of_mem_subring hAc χ hχ hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)]
    congr 1
    ext I
    rw [coeff_mapSubringCoeffs, coeff_map]
    exact hχK _ ((hmk j).2 I).1
  set d := (minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := T.K')) (evalMapRestrictTaylorHom hO ζ ψ y₀')).natDegree with hd
  have hroot : ∑ j ∈ Finset.range (d + 1), Desingularization.NonarchimedeanAnalysis.evalTsum ω (map i (mk j)) * (χ y₀') ^ j = 0 := by
    have hA0 : (∑ j ∈ Finset.range (d + 1), (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmemE j⟩ : A) * y₀' ^ j) = 0 :=
      Subtype.ext (by simpa using hrelP)
    have := congrArg χ hA0
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hχe]
  obtain ⟨σ₀, hσn, hσK, z, hz1, hzτ, hzY⟩ := exists_ringEquiv_point_evalTsum_eq_of_isRoot i hi hO ζ hζ hKA ψ hψ hψK hwA hMT hRootOfMinpolyConjugate hac
    E.big.sph E.big.onto T.sph hcard T.small.2 hAc hw D.b hbA hspan hgE b' hb' hspanE y₀' hy₀1 mk
    hmk hev ω hω (χ y₀') hroot
  set χ' : A →+* E.Q := (σ₀ : E.Q →+* E.Q).comp ((FiberSystems.TranslationComposition.evalTateRingHom z hz1).comp ψ) with hχ'_def
  have hχ'a : ∀ a, χ' a = σ₀ (Desingularization.NonarchimedeanAnalysis.evalTsum z ((ψ a : TateAlgebra m E.Q) : MvPowerSeries (Fin m) E.Q)) := fun a => rfl
  have hχeq : χ = χ' := by
    refine hsep χ χ' hχ (fun a => ?_) (fun x hx => hχK ⟨x, hKA x hx⟩ hx) (fun x hx => ?_)
      (fun l => rfl) (fun l => ?_) ?_
    · rw [hχ'a, hσn]
      exact (FiberSystems.TranslationComposition.norm_evalTsum_le hz1 (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (ψ a).2)).trans (hψ a).le
    · rw [hχ'a, hψK x hx, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hσK x hx]
    · rw [hχ'a]
      have := hzτ l
      rw [basisSeries] at this
      rw [this, RingEquiv.apply_symm_apply]
    · rw [hχ'a, hzY, RingEquiv.apply_symm_apply]
  have hk : ∀ c : k, σ₀ (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    have h1 : algebraMap k E.Q c = i (algebraMap k P c) := (E.i.commutes c).symm
    rw [h1, hσK _ (T.le₁ (T.P₀_k c))]
  refine ⟨AlgEquiv.ofRingEquiv (f := σ₀) hk, ⟨fun x => hσn x, ?_⟩, z, hz1, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hσK x hx
  · intro y x hxy
    rw [hχeq, hχ'a]
    show σ₀ _ = σ₀ _
    congr 2
    rw [mapRestrictTaylorHom_coe]
    congr 2
    exact Subtype.ext hxy.symm

end Desingularization.LogResolution.DeckTransformations
