import Desingularization.LogResolution.OrthonormalFrames.RestrictedTaylorEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q))
  {K' : Subfield P} {A : Subring P} (hKA : ∀ x ∈ K', x ∈ A)
  (ψ : A →+* TateAlgebra m Q) (hψ : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm ((ψ x : TateAlgebra m Q) : MvPowerSeries (Fin m) Q) = ‖(x : P)‖)
  (hψK : ∀ x (hx : x ∈ K'), ψ ⟨x, hKA x hx⟩ = algebraMap Q (TateAlgebra m Q) (i x))
  {w : Fin m → P} (hwA : ∀ l, w l ∈ A)

include hi hζ in
lemma cardinal_coeffFieldImage_lt_normResidueField (hcard : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hcard0 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    Cardinal.mk (coeffFieldImage i hO ζ (K' := K')) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (carrierImage hO ζ)) ∧
      Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (carrierImage hO ζ)) := by
  have h1 : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (carrierImage hO ζ)) :=
    (mk_normResidueField_le_of_isometry i hi).trans (mk_normResidueField_le_of_isometry (carrierEmbedding hO ζ).rangeRestrictField
      (norm_rangeRestrictField _ (norm_carrierEmbedding hO ζ hζ)))
  have h2 : Cardinal.mk (coeffFieldImage i hO ζ (K' := K')) = Cardinal.mk K' :=
    Cardinal.mk_congr ((carrierEmbedding hO ζ).comp (i.comp K'.subtype)).rangeRestrictFieldEquiv.toEquiv.symm
  exact ⟨h2 ▸ hcard.trans_le h1, hcard0.trans_le h1⟩

include hi hζ hψ hψK in
theorem exists_minpoly_coeff_eq_evalTsum_restricted {p : ℕ} [CharP Q p] (hMT : MinpolyCoeffMemTate.{u}) (hMI : MinpolyCoeffMemTateDescent.{u} p)
    (hac : IsAlgClosed Q) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hK'sph : Desingularization.AbsorbingWords.SphericallyComplete K')
    (hcard : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hcard0 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1)
    {s : ℕ} (b : Fin s → P) (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G))
    {s' : ℕ} (b' : Fin s' → TateAlgebra m Q) (hb' : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b' j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : TateAlgebra m Q, ∃ c : Fin s' → TateAlgebra m Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b' j)
    (y : A) (hy : ‖(y : P)‖ ≤ 1) :
    ∃ mk : ℕ → MvPowerSeries (Fin m) P,
      (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧
      ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) (mk j)) =
        ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).coeff j : H) := by
  have : CharP H p := charP_of_injective_ringHom (carrierEmbedding hO ζ).injective p
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hι := norm_carrierEmbedding hO ζ hζ
  have hG := isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE
  have hcP := cardinal_coeffFieldImage_lt_normResidueField i hi hO ζ hζ hcard hcard0
  have halg := isAlgebraic_evalMapRestrictTaylorHom i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw b hbA hspan y
  have hmt := memTateAlgebra_minpoly_coeff_carrierAdjoinClosure hO ζ hζ ψ hψ hwA hMT hsph honto hw hgE b' hb' hspanE (evalMapRestrictTaylorHom hO ζ ψ y)
    ⟨ψ y, rfl⟩ (by rw [norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ]; exact hy)
  set jK : K' →+* H := (carrierEmbedding hO ζ).comp (i.comp K'.subtype) with hjK
  have hj : ∀ x : K', ‖jK x‖ = ‖x‖ := fun x => by
    rw [hjK, RingHom.comp_apply, hι, RingHom.comp_apply, hi]; rfl
  have hle : coeffFieldImage i hO ζ (K' := K') ≤ carrierImage hO ζ := by
    rintro _ ⟨x, rfl⟩; exact ⟨i x, rfl⟩
  have hmi := hMI H (carrierImage hO ζ) (coeffFieldImage i hO ζ (K' := K')) (coeffFieldAdjoinClosure i hO ζ ψ hwA) (carrierAdjoinClosure hO ζ ψ hwA) m
    (basisSeriesImage hO ζ hτR) (evalMapRestrictTaylorHom hO ζ ψ y) (isMaximalValuedField_fieldRange _ hι hac hsph honto) hle
    (CoefficientMaps.sphericallyComplete_fieldRange jK hj hK'sph) hcP.1 hcP.2 hG rfl halg rfl hmt
  choose c hcR hcK hce using hmi
  have hpull : ∀ j, ∃ c0 : MvPowerSeries (Fin m) K', map jK c0 = c j := fun j =>
    exists_map_eq_of_coeff_mem_range jK (c j) (fun I => (hcK j I).1)
  choose c0 hc0 using hpull
  have hcoeff : ∀ j I, coeff I (c j) = (carrierEmbedding hO ζ).comp i (coeff I (map K'.subtype (c0 j))) := by
    intro j I; rw [← hc0 j, coeff_map, coeff_map]; rfl
  have hnorm : ∀ j I, ‖coeff I (c j)‖ = ‖coeff I (map K'.subtype (c0 j))‖ := by
    intro j I; rw [hcoeff, RingHom.comp_apply, hι, hi]
  refine ⟨fun j => map K'.subtype (c0 j), fun j => ⟨fun ε hε => ?_, fun I => ⟨?_, ?_⟩⟩, fun j => ?_⟩
  · simpa only [hnorm] using hcR j ε hε
  · rw [coeff_map]; exact (coeff I (c0 j)).2
  · rw [← hnorm]; exact (hcK j I).2
  · have : map ((carrierEmbedding hO ζ).comp i) (map K'.subtype (c0 j)) = c j := by
      ext I; rw [coeff_map, ← hcoeff]
    rw [this, hce j]

include hζ hψ in
lemma eq_of_evalMapRestrictTaylorHom_eq {x y : A} (h : evalMapRestrictTaylorHom hO ζ ψ x = evalMapRestrictTaylorHom hO ζ ψ y) : x = y := by
  have h0 : evalMapRestrictTaylorHom hO ζ ψ (x - y) = 0 := by rw [map_sub, h, sub_self]
  have := norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ (x - y)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (Subtype.ext (by simpa using (norm_eq_zero.1 this.symm)))

include hi hζ hψ hψK in
lemma sum_evalTsum_mul_pow_eq_zero (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) (y : A)
    (mk : ℕ → MvPowerSeries (Fin m) P)
    (hmk : ∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1)
    (hev : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) (mk j)) =
      ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).coeff j : H)) :
    ∑ j ∈ Finset.range ((minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)).natDegree + 1),
      Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) * (y : P) ^ j = 0 := by
  set μ := minpoly (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y) with hμ
  have hmem : ∀ j, Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j) ∈ A := fun j =>
    evalTsum_mem_of_isClosed hAc hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)
  have hLe : ∀ j, evalMapRestrictTaylorHom hO ζ ψ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmem j⟩ = (μ.coeff j : H) := fun j => by
    rw [evalMapRestrictTaylorHom_evalTsum i hO ζ hζ hKA ψ hψ hψK hwA hAc hw (hmk j).1 (fun I => ((hmk j).2 I).1), hev j]
  have hsum : (∑ j ∈ Finset.range (μ.natDegree + 1), (⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (mk j), hmem j⟩ : A) * y ^ j) = 0 := by
    apply eq_of_evalMapRestrictTaylorHom_eq hO ζ hζ ψ hψ
    rw [map_sum, map_zero]
    have := minpoly.aeval (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y)
    rw [← hμ, Polynomial.aeval_eq_sum_range] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hLe, Algebra.smul_def]; rfl
  have := congrArg (fun a : A => (a : P)) hsum
  simpa using this

include hζ in
lemma eq_one_of_evalTsum_map_eq_one {E : Type u} [NormedField E] (j : E →+* H) (hG : IsGaussVariables (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)))
    (hj : ∀ x, j x ∈ carrierImage hO ζ) (hjn : ∀ x, ‖j x‖ = ‖x‖)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (h1 : Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map j c) = 1) :
    c = 1 := by
  have h := RestrictedSeriesEvaluation.eq_of_evalTsum_eq (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) hG (isRestricted_map j hjn hc)
    (FiberSystems.TranslationComposition.isRestricted_one) (fun I => by rw [coeff_map]; exact hj _)
    (fun I => by rw [coeff_one]; split_ifs; exacts [(carrierImage hO ζ).one_mem, (carrierImage hO ζ).zero_mem])
    (by rw [h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one])
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, ← map_one (MvPowerSeries.map (σ := Fin m) j), coeff_map] at this
  exact j.injective this

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
