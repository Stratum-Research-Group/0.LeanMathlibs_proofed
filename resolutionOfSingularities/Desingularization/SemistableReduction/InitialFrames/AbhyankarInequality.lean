import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.IdentityCoordinates
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.AbhyankarInequality.SpectralValuation
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarInequality
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.InitialModel
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}

lemma valIndep_map_algEquiv (e : K ≃ₐ[k] K') (h : ∀ x, v' (e x) = v x) {m : ℕ} {x : Fin m → K}
    (hx : Desingularization.MultiplicativelyIndependentValues v x) : Desingularization.MultiplicativelyIndependentValues v' fun i => e (x i) := by
  refine ⟨fun i => by simpa using hx.1 i, fun a ha => hx.2 a ?_⟩
  simpa only [h] using ha

lemma resIndep_map_algEquiv (e : K ≃ₐ[k] K') (h : ∀ x, v' (e x) = v x) {m : ℕ} {W : Fin m → K}
    (hW : Desingularization.AlgebraicIndependentResidues k v W) : Desingularization.AlgebraicIndependentResidues k v' fun i => e (W i) := by
  intro Q hQ
  have h1 : MvPolynomial.aeval (fun i => e (W i)) Q = e (MvPolynomial.aeval W Q) :=
    (MvPolynomial.comp_aeval_apply W (e : K →ₐ[k] K') Q).symm
  rw [h1, h, hW Q hQ]

lemma ratRank_eq_of_algEquiv (e : K ≃ₐ[k] K') (h : ∀ x, v' (e x) = v x) : Desingularization.rationalRank v' = Desingularization.rationalRank v := by
  have h' : ∀ x, v (e.symm x) = v' x := fun x => by rw [← h, e.apply_symm_apply]
  have hs : {m | ∃ x : Fin m → K', Desingularization.MultiplicativelyIndependentValues v' x} = {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues v x} := by
    ext m
    exact ⟨fun ⟨x, hx⟩ => ⟨_, valIndep_map_algEquiv e.symm h' hx⟩, fun ⟨x, hx⟩ => ⟨_, valIndep_map_algEquiv e h hx⟩⟩
  rw [Desingularization.rationalRank, Desingularization.rationalRank, hs]

lemma resTrdeg_eq_of_algEquiv (e : K ≃ₐ[k] K') (h : ∀ x, v' (e x) = v x) : Desingularization.residueTrdeg k v' = Desingularization.residueTrdeg k v := by
  have h' : ∀ x, v (e.symm x) = v' x := fun x => by rw [← h, e.apply_symm_apply]
  have hs : {m | ∃ W : Fin m → K', Desingularization.AlgebraicIndependentResidues k v' W} = {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k v W} := by
    ext m
    exact ⟨fun ⟨x, hx⟩ => ⟨_, resIndep_map_algEquiv e.symm h' hx⟩, fun ⟨x, hx⟩ => ⟨_, resIndep_map_algEquiv e h hx⟩⟩
  rw [Desingularization.residueTrdeg, Desingularization.residueTrdeg, hs]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma ratRank_add_resTrdeg_le_trdeg [Desingularization.PerfectBaseField k] {v : Valuation K ℝ≥0} (hv : Desingularization.IsRankOneFunctionFieldValuation k v) {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (ι : K →ₐ[k] P) (hι : ∀ g, ‖ι g‖ = v g) :
    ((Desingularization.rationalRank v + Desingularization.residueTrdeg k v : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K := by
  have := hB.ac
  let w : Valuation P ℝ≥0 := NormedField.valuation (K := P)
  have hw : ImmediateExtensions.IsTrivialOnBase k P w := fun c hc => by
    apply NNReal.coe_injective
    simpa [w, NormedField.valuation_apply] using hB.triv c hc
  let e : K ≃ₐ[k] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have he : ∀ x, Desingularization.restrict w ι.fieldRange (e x) = v x := fun x => by
    apply NNReal.coe_injective
    change ‖ι x‖ = _
    exact hι x
  have : Algebra.EssFiniteType k K := hv.1
  have hess : Algebra.EssFiniteType k ι.fieldRange :=
    Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  have h3 := (ImmediateExtensions.abhyankarInequality_of_isTrivialOnBase hw ι.fieldRange hess hw).2.2
  rw [ratRank_eq_of_algEquiv e he, resTrdeg_eq_of_algEquiv e he] at h3
  exact h3.trans (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)

lemma card_eq_trdeg_of_isSeparatingTranscendenceBasis {n : ℕ} {t : Fin n → K} (ht : IsSeparatingTranscendenceBasis k t) :
    (n : Cardinal.{u}) = Algebra.trdeg k K := by
  have hb : IsTranscendenceBasis k t := by
    refine ht.1.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) K :=
      ⟨fun g => (ht.2 g).isIntegral.isAlgebraic⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this

lemma exists_big_norm_eq_valuation (hB : UniversalPolydiscs.ExistsBigExtension k) {v : Valuation K ℝ≥0} (hv : Desingularization.IsRankOneFunctionFieldValuation k v) :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
      Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P ∧ ∀ g, ‖ι g‖ = v g := by
  let φ : K →+* ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v := (WithAbs.equiv (ImmediateExtensions.AlgClosedValuationExtension.toAbsoluteValue v)).symm.toRingHom
  let _ : Algebra k (ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v) := (φ.comp (algebraMap k K)).toAlgebra
  have hn : ∀ c : k, c ≠ 0 → ‖algebraMap k (ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v) c‖ = 1 := fun c hc => by
    have h1 := hv.2.1 c hc
    change ((v (algebraMap k K c) : ℝ≥0) : ℝ) = 1
    rw [h1]; rfl
  obtain ⟨Q, i1, i2, i3, i, hQ, hI, -⟩ := hB (ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v) hn 0
  let ι : K →ₐ[k] Q :=
    { (i : ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v →+* Q).comp φ with commutes' := fun c => i.commutes c }
  refine ⟨Q, i1, i2, i3, ι, hQ, fun g => ?_⟩
  change ‖i (φ g)‖ = _
  rw [hI]
  rfl
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n : ℕ}

noncomputable def powerSeriesModelTop (ι : K →ₐ[k] P) (t : Fin n → K) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P)
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι Φ) : PowerSeriesModel p ι t n where
  M := ⊤
  a := 0
  pow_mem _ := IntermediateField.mem_top
  base_mem _ := IntermediateField.mem_top
  Φ := Φ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom
  vc :=
    { const := fun h => hΦ.const h.1
      contr := fun h I => hΦ.contr h.1 I
      gen := fun N m c hc => by
        obtain ⟨r, h, a, h1, h2⟩ := hΦ.gen N m c hc
        exact ⟨r, fun s => ⟨h s, IntermediateField.mem_top⟩, a, h1, h2⟩ }
  base m := fun _ _ m' _ => m'.2

lemma hasNormPreservingFiberCoords_of_level_eq {ι : K →ₐ[k] P} {t : Fin n → K} (S : PowerSeriesModel p ι t n) : S.HasFiberRestrictionCoordsBoundingCoeffs := by
  classical
  have : IsEmpty (Desingularization.NonarchimedeanAnalysis.FrameIndex n n) := ⟨fun l => absurd l.2 (not_le.2 l.1.2)⟩
  refine ⟨isEmptyElim, fun l => isEmptyElim l, fun G I => ⟨0, ?_⟩⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty G]
  simp [MvPowerSeries.algebraMap_apply]
end

end Desingularization.SemistableReduction.AffinoidFrames.InitialModel
