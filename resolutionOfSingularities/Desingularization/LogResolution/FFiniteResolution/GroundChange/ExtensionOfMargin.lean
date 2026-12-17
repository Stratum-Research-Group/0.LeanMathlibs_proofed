import Desingularization.LogResolution.FFiniteResolution.GroundChange.FiniteFiberOfSeparated
import Desingularization.LogResolution.IsometricExtensions.GaussPointTensorSpectrum
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem Desingularization.LogResolution.FiberSystems.GaussNorm

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence

variable {A : Type u} [CommRing A] (v : Valuation A ℝ≥0)

lemma exists_eq_div_toNormedFractionField (q : normedFractionField v) : ∃ a b : A, q = toNormedFractionField v a / toNormedFractionField v b := by
  obtain ⟨x, y, -, hxy⟩ := IsFractionRing.div_surjective (A := A ⧸ v.supp) (WithAbs.equiv (fractionAbsoluteValue v) q)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨a, b, ?_⟩
  apply (WithAbs.equiv (fractionAbsoluteValue v)).injective
  rw [map_div₀, ← hxy]
  rfl

end ResidualIndependence

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence

theorem exists_extension_of_margin (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : ExistsExtensionOfMargin k p := by
  intro j P _ _ _ G β _ A Kh ρ' h0 h1
  classical
  have : CharP G.E p :=
    charP_of_injective_ringHom (f := G.ψ.comp ((algebraMap P G.O).comp (algebraMap k P)))
      (RingHom.injective _) p
  have : CharP A.kst p := A.al.charP A.al.injective p
  obtain ⟨T, ⟨hTt, hTc⟩, -⟩ :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p A.kst (Sum.elim A.s0 A.ss) ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.isPBasis_iff_isPBasis p _).1 A.pb)
  set lN : ℝ≥0 := ⟨ρ', h0.le⟩ with hlN_def
  have hlN : 0 < lN := h0
  obtain ⟨H, iH, uH, cH, aH, f1, hf1⟩ := existsIsometricCompleteAlgClosed.{u} (normedFractionField (gaussValuation (j := A.e'') (S := G.E) lN hlN))
  set Ψ : MvPolynomial (Fin A.e'') G.E →+* H := f1.comp (toNormedFractionField (gaussValuation (j := A.e'') (S := G.E) lN hlN)) with hΨ_def
  have hΨ : ∀ F, ‖Ψ F‖ = (Desingularization.LogResolution.FiberSystems.GaussNorm.gaussNorm lN F : ℝ) := fun F => by
    simp only [Ψ, RingHom.comp_apply, hf1, norm_toNormedFractionField]; rfl
  set Lf : Subfield H := f1.fieldRange with hLf
  set K : Subfield H := Lf.topologicalClosure with hK
  have : CompleteSpace K := (Subfield.isClosed_topologicalClosure Lf).completeSpace_coe
  have hmem : ∀ F, Ψ F ∈ K := fun F => Subfield.le_topologicalClosure Lf (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
  let emb : G.E →+* K := (Ψ.comp MvPolynomial.C).codRestrict K (fun x => hmem _)
  let Y : Fin A.e'' → K := fun b => ⟨Ψ (MvPolynomial.X b), hmem _⟩
  have hemb : ∀ x, ((emb x : K) : H) = Ψ (MvPolynomial.C x) := fun x => rfl
  have hev : ∀ F, ((MvPolynomial.eval₂ emb Y F : K) : H) = Ψ F := by
    intro F
    have h1 := MvPolynomial.eval₂_comp_left K.subtype emb Y F
    simp only [Subfield.coe_subtype] at h1
    rw [h1]
    have h2 : Ψ = MvPolynomial.eval₂Hom (K.subtype.comp emb) (K.subtype ∘ Y) := by
      apply MvPolynomial.ringHom_ext
      · intro s; simp [emb]
      · intro m; simp [Y]
    rw [h2]; rfl
  have hnev : ∀ F, ‖MvPolynomial.eval₂ emb Y F‖ = (Desingularization.LogResolution.FiberSystems.GaussNorm.gaussNorm lN F : ℝ) := fun F => by
    rw [← hΨ F, ← hev F]; rfl
  have hY : ∀ b, ‖Y b‖ = ρ' := fun b => by
    change ‖Ψ (MvPolynomial.X b)‖ = ρ'
    rw [hΨ, gaussNorm_X]; rfl
  have hembn : ∀ x, ‖emb x‖ = ‖x‖ := fun x => by
    change ‖Ψ (MvPolynomial.C x)‖ = ‖x‖
    rw [hΨ, gaussNorm_C]; rfl
  let _ : LinearOrder (Fin A.e0 ⊕ Fin A.e'') := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  let Y' : Fin A.e0 ⊕ Fin A.e'' → K := Sum.elim 0 Y
  have hY'le : ∀ m, ‖Y' m‖ ≤ ρ' := by
    intro m; cases m with
    | inl i => simp [Y', h0.le]
    | inr b => simp [Y', hY]
  have hY'lt : ∀ m, ‖Y' m‖ < 1 := fun m => (hY'le m).trans_lt h1
  let g : A.kst →+* K := emb.comp A.al
  have hg : ∀ c, ‖g c‖ ≤ 1 := fun c => by
    change ‖emb (A.al c)‖ ≤ 1
    rw [hembn]; exact A.al_le c
  let Φ : A.kst →+* MvPowerSeries (Fin A.e0 ⊕ Fin A.e'') K := (MvPowerSeries.map g).comp T
  have hΦc : ∀ c I, ‖coeff I (Φ c)‖ ≤ 1 := fun c I => by
    simp only [Φ, RingHom.comp_apply, MvPowerSeries.coeff_map]; exact hg _
  have hbdd : ∀ c, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ c) := fun c => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (hΦc c)
  let Φ' : A.kst →+* boundedSubring (Fin A.e0 ⊕ Fin A.e'') K := Φ.codRestrict _ hbdd
  let alP : A.kst →+* K := (evalRingHomBounded hY'lt).comp Φ'
  have halP : ∀ c, alP c = Desingularization.NonarchimedeanAnalysis.evalTsum Y' (Φ c) := fun c => rfl
  have hΦt : ∀ i, Φ (Sum.elim A.s0 A.ss i) = C (g (Sum.elim A.s0 A.ss i)) + X i := fun i => by
    simp only [Φ, RingHom.comp_apply, hTt i, map_add, MvPowerSeries.map_X, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.map_C]
  refine ⟨{
    ρ' := ρ'
    ρ'_pos := h0
    ρ'_lt := h1
    KbP := K
    emb := emb
    emb_iso := hembn
    Y := Y
    gauss_ge := ?_
    gauss_le := ?_
    dense := ?_
    alP := alP
    alP_ss := ?_
    alP_s0 := ?_
    alP_le := ?_
    EP := (Subfield.closure ((emb '' (Kh : Set G.E)) ∪ Set.range alP)).topologicalClosure
    EP_eq := rfl }, rfl⟩
  · intro F I
    rw [hnev]
    have := weightedCoeffNorm_le_gaussNorm lN F I
    have h2 := NNReal.coe_le_coe.2 this
    have hlc : (lN : ℝ) = ρ' := rfl
    simpa [Desingularization.LogResolution.FiberSystems.GaussNorm.weightedCoeffNorm, hlc] using h2
  · intro F c hc
    have hc0 : 0 ≤ c := le_trans (by positivity) (hc 0)
    rw [hnev]
    have hlc : (lN : ℝ) = ρ' := rfl
    have := gaussNorm_le_of_forall_weightedCoeffNorm_le lN F ⟨c, hc0⟩ (fun I => by
      apply NNReal.coe_le_coe.1
      change ((Desingularization.LogResolution.FiberSystems.GaussNorm.weightedCoeffNorm lN F I : ℝ)) ≤ c
      simpa [Desingularization.LogResolution.FiberSystems.GaussNorm.weightedCoeffNorm, hlc] using hc I)
    exact_mod_cast this
  · intro x ε hε
    have hx : (x : H) ∈ closure (Lf : Set H) := x.2
    obtain ⟨y, hyL, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨q, rfl⟩ := RingHom.mem_fieldRange.1 hyL
    obtain ⟨a, b, rfl⟩ := exists_eq_div_toNormedFractionField _ q
    refine ⟨a, b, ?_⟩
    have e1 : ((MvPolynomial.eval₂ emb Y a / MvPolynomial.eval₂ emb Y b : K) : H) = Ψ a / Ψ b := by
      rw [Subfield.coe_div, hev, hev]
    change ‖((x - MvPolynomial.eval₂ emb Y a / MvPolynomial.eval₂ emb Y b : K) : H)‖ < ε
    rw [Subfield.coe_sub, e1]
    rw [dist_eq_norm, map_div₀] at hxy
    exact hxy
  · intro b
    rw [halP]
    have := hΦt (Sum.inr b)
    simp only [Sum.elim_inr] at this
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hY'lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  · intro i
    rw [halP]
    have := hΦt (Sum.inl i)
    simp only [Sum.elim_inl] at this
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hY'lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    simp [Y', g]
  · intro c
    rw [halP]
    have h := norm_evalTsum_sub_constantCoeff_le h0.le h1.le hY'le hY'lt (hbdd c) zero_le_one (fun I _ => hΦc c I)
    have hcc : constantCoeff (Φ c) = emb (A.al c) := by
      simp only [Φ, RingHom.comp_apply, MvPowerSeries.constantCoeff_map, hTc]; rfl
    rw [hcc, one_mul] at h
    exact h

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
