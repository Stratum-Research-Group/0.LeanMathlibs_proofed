import Desingularization.LogResolution.OrthonormalFrames.TateAlgebraHom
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

noncomputable def evalMapRestrictTaylorHom : A →+* H := (tateAlgebraHom hO ζ).comp ψ

noncomputable def coeffFieldImage : Subfield H := ((carrierEmbedding hO ζ).comp (i.comp K'.subtype)).fieldRange

noncomputable def basisSeries (l : Fin m) : MvPowerSeries (Fin m) Q := (ψ ⟨w l, hwA l⟩ : TateAlgebra m Q)

lemma isRestricted_basisSeries (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (basisSeries ψ hwA l) := (ψ ⟨w l, hwA l⟩).2

include hψ in
lemma coeffNormLeOne_basisSeries (hw : ∀ l, ‖w l‖ ≤ 1) (l : Fin m) : CoeffNormLeOne (basisSeries ψ hwA l) := fun I =>
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (isRestricted_basisSeries ψ hwA l)) I).trans ((hψ _).trans_le (hw l))

include hζ hψ in
lemma norm_evalMapRestrictTaylorHom (x : A) : ‖evalMapRestrictTaylorHom hO ζ ψ x‖ = ‖(x : P)‖ := by
  rw [evalMapRestrictTaylorHom, RingHom.comp_apply, norm_tateAlgebraHom hO ζ hζ, hψ]

lemma evalMapRestrictTaylorHom_var (l : Fin m) : evalMapRestrictTaylorHom hO ζ ψ ⟨w l, hwA l⟩ = basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA) l := rfl

include hψK in
lemma evalMapRestrictTaylorHom_of_mem_coeffField (x : P) (hx : x ∈ K') : evalMapRestrictTaylorHom hO ζ ψ ⟨x, hKA x hx⟩ = carrierEmbedding hO ζ (i x) := by
  rw [evalMapRestrictTaylorHom, RingHom.comp_apply, hψK x hx, tateAlgebraHom_apply]
  exact boundedSeriesHom_congr hO ζ _ (coe_algebraMap (i x))

include hψK hζ hψ in
lemma evalMapRestrictTaylorHom_evalTsum (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) {c : MvPowerSeries (Fin m) P}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K') :
    evalMapRestrictTaylorHom hO ζ ψ ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w c, evalTsum_mem_of_isClosed hAc hw hwA hc (fun I => hKA _ (hcK I))⟩ =
      Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) c) := by
  rw [map_evalTsum_of_mem_subring hAc (evalMapRestrictTaylorHom hO ζ ψ) (fun x => (norm_evalMapRestrictTaylorHom hO ζ hζ ψ hψ x).le) hw hwA hc]
  congr 1
  ext I
  rw [coeff_mapSubringCoeffs, coeff_map, RingHom.comp_apply, ← evalMapRestrictTaylorHom_of_mem_coeffField i hO ζ hKA ψ hψK _ (hcK I)]

noncomputable def coeffFieldAdjoinClosure : Subfield H := (adjoinVariables (coeffFieldImage i hO ζ (K' := K')) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA))).topologicalClosure

include hζ hi in
lemma memTateAlgebra_coeffFieldImage_evalTsum {c : MvPowerSeries (Fin m) P} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hcK : ∀ I, coeff I c ∈ K') {ρ : ℝ} (hρ : ∀ I, ‖coeff I c‖ ≤ ρ) :
    MemTateAlgebra (coeffFieldImage i hO ζ (K' := K')) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) ρ
      (Desingularization.NonarchimedeanAnalysis.evalTsum (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) (map ((carrierEmbedding hO ζ).comp i) c)) := by
  have hj : ∀ x, ‖((carrierEmbedding hO ζ).comp i) x‖ = ‖x‖ := fun x => by
    rw [RingHom.comp_apply, norm_carrierEmbedding hO ζ hζ, hi]
  refine ⟨_, isRestricted_map _ hj hc, fun I => ⟨?_, ?_⟩, rfl⟩
  · rw [coeff_map]
    exact ⟨⟨coeff I c, hcK I⟩, rfl⟩
  · rw [coeff_map, hj]; exact hρ I

include hψK hζ hψ hi in
lemma isAlgebraic_evalMapRestrictTaylorHom (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) {s : ℕ} (b : Fin s → P)
    (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (y : A) : IsAlgebraic (coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) (evalMapRestrictTaylorHom hO ζ ψ y) := by
  have hw' := norm_basisSeriesImage_le_one hO ζ hζ (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA)
  refine isAlgebraic_of_mem_span _ (evalMapRestrictTaylorHom hO ζ ψ).range (fun j => evalMapRestrictTaylorHom hO ζ ψ ⟨b j, hbA j⟩) ?_ ⟨y, rfl⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hca⟩ := hspan a a.2
  choose cs hcsR hcsK hcse using hc
  have hcA : ∀ j, c j ∈ A := fun j => by
    rw [← hcse j]; exact evalTsum_mem_of_isClosed hAc hw hwA (hcsR j) (fun I => hKA _ (hcsK j I).1)
  have ha : a = ∑ j, (⟨c j, hcA j⟩ : A) * ⟨b j, hbA j⟩ := by
    apply Subtype.ext; rw [hca]; simp
  rw [ha, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hmem : evalMapRestrictTaylorHom hO ζ ψ ⟨c j, hcA j⟩ ∈ coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K') := by
    have e : (⟨c j, hcA j⟩ : A) = ⟨Desingularization.NonarchimedeanAnalysis.evalTsum w (cs j), evalTsum_mem_of_isClosed hAc hw hwA (hcsR j)
        (fun I => hKA _ (hcsK j I).1)⟩ := Subtype.ext (hcse j).symm
    rw [e, evalMapRestrictTaylorHom_evalTsum i hO ζ hζ hKA ψ hψ hψK hwA hAc hw (hcsR j) (fun I => (hcsK j I).1)]
    apply TateFractionField.tateAlgebra_subset_closure_adjoinVariables rfl
    exact TateFractionField.mem_tateAlgebra_of_memTateAlgebra hw' (memTateAlgebra_coeffFieldImage_evalTsum i hi hO ζ hζ ψ hwA (hcsR j)
      (fun I => (hcsK j I).1) (fun I => (hcsK j I).2))
  have : evalMapRestrictTaylorHom hO ζ ψ (⟨c j, hcA j⟩ * ⟨b j, hbA j⟩) =
      (⟨_, hmem⟩ : coeffFieldAdjoinClosure i hO ζ ψ hwA (K' := K')) • evalMapRestrictTaylorHom hO ζ ψ ⟨b j, hbA j⟩ := by
    rw [map_mul]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

noncomputable def carrierImage : Subfield H := (carrierEmbedding hO ζ).fieldRange

noncomputable def carrierAdjoinClosure : Subfield H := (adjoinVariables (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA))).topologicalClosure

include hζ hψ in
lemma memTateAlgebra_minpoly_coeff_carrierAdjoinClosure (hMT : MinpolyCoeffMemTate.{u}) (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hw : ∀ l, ‖w l‖ ≤ 1)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (basisSeries ψ hwA) G))
    {s : ℕ} (b : Fin s → TateAlgebra m Q) (hb : ∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (b j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : TateAlgebra m Q, ∃ c : Fin s → TateAlgebra m Q,
      (∀ j, Desingularization.NonarchimedeanAnalysis.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, compHom (basisSeries ψ hwA) (coeffNormLeOne_basisSeries ψ hψ hwA hw) (isRestricted_basisSeries ψ hwA) (c j) * b j)
    (x : H) (hx : x ∈ (tateAlgebraHom hO ζ).range) (hx1 : ‖x‖ ≤ 1) (j : ℕ) :
    MemTateAlgebra (carrierImage hO ζ) (basisSeriesImage hO ζ (isRestricted_basisSeries ψ hwA)) 1
      ((minpoly (carrierAdjoinClosure hO ζ ψ hwA) x).coeff j : carrierAdjoinClosure hO ζ ψ hwA) := by
  have hτ := coeffNormLeOne_basisSeries ψ hψ hwA hw
  have hτR := isRestricted_basisSeries ψ hwA
  have hι := norm_carrierEmbedding hO ζ hζ
  have hmemP : ∀ a, carrierEmbedding hO ζ a ∈ carrierImage hO ζ := fun a => ⟨a, rfl⟩
  have hA : ∀ y ρ, MemTateAlgebra (carrierImage hO ζ) (basisSeriesImage hO ζ hτR) ρ y → y ∈ (tateAlgebraHom hO ζ).range := by
    rintro _ ρ ⟨c, hcR, hcP, rfl⟩
    obtain ⟨c₀, rfl⟩ := exists_map_eq_of_coeff_mem_range (carrierEmbedding hO ζ) c (fun I => (hcP I).1)
    have hc₀ : Desingularization.NonarchimedeanAnalysis.IsRestricted c₀ := fun ε hε => by simpa only [coeff_map, hι] using hcR ε hε
    exact ⟨compHom (basisSeries ψ hwA) hτ hτR ⟨c₀, hc₀⟩, tateAlgebraHom_compHom hO ζ hζ hτ hτR _⟩
  refine hMT H (carrierImage hO ζ) (carrierAdjoinClosure hO ζ ψ hwA) (tateAlgebraHom hO ζ).range m s (basisSeriesImage hO ζ hτR) (fun j => tateAlgebraHom hO ζ (b j))
    (isClosed_fieldRange_of_sphericallyComplete _ hι hsph) (fun r hr => ?_) (isGaussVariables_basisSeriesImage hO ζ hζ hτ hτR hgE) rfl
    (fun j => ⟨⟨b j, rfl⟩, by rw [norm_tateAlgebraHom hO ζ hζ]; exact hb j⟩) hA ?_ x hx hx1 j
  · obtain ⟨a, ha⟩ := honto r hr; exact ⟨_, hmemP a, by rw [hι, ha]⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨c, hc, hfc⟩ := hspanE f
    refine ⟨fun j => tateAlgebraHom hO ζ (compHom (basisSeries ψ hwA) hτ hτR (c j)), fun j => ?_, ?_⟩
    · beta_reduce
      rw [tateAlgebraHom_compHom hO ζ hζ hτ hτR]
      refine ⟨_, isRestricted_map _ hι (c j).2, fun I => ⟨?_, ?_⟩, rfl⟩
      · rw [coeff_map]; exact hmemP _
      · rw [coeff_map, hι, norm_tateAlgebraHom hO ζ hζ]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (FiberSystems.TranslationComposition.IsRestricted.hasBoundedCoeffs (c j).2) I).trans (hc j)
    · conv_lhs => rw [hfc]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
