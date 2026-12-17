import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.GenericTaylorMap
import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismOfFiberSystem
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FiberSystems.GenericTaylorMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {p : ℕ}

theorem exists_isConjugatePair_taylor_of_isFiberSystem [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] (hV : FiberSystemBaseChangeAndVolume k p) (hU : IsometryExtends.{u})
    (hBE : ExistsBigIsometricExtension k)
    {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n j : ℕ} (hj : j ≤ n) (t' : Fin n → L)
    (hsep : IsRelativePBasis (⊥ : IntermediateField k L) t') (η : L →ₐ[k] P)
    (Φ : L →ₐ[k] MvPowerSeries (Fin n) P) (hfib : IsFiberSystem ⊥ t' η Φ) (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (b : Fin j → L) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hβ : ∀ m, Φ (b m) = rename (baseEmbedding hj) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hlin : (Matrix.of fun m l : Fin j => coeff (Finsupp.single l 1) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det ≠ 0) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
      (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧
      (∀ m, constantCoeff (τ m) = 0) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
        (fun m => map ξ (G.taylor (G.ψ (β m)))) ∅ ∅ := by
  classical
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hac : IsAlgClosed P := hP.ac
  letI : Algebra k G.E := ((G.ψ.comp (algebraMap P G.O)).comp (algebraMap k P)).toAlgebra
  have hψC : ∀ x : P, ‖G.ψ (algebraMap P G.O x)‖ = ‖x‖ := by
    intro x
    rw [G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) x) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k G.E c‖ = 1 := fun c hc => by
    show ‖G.ψ (algebraMap P G.O (algebraMap k P c))‖ = 1
    rw [hψC]; exact hP.triv c hc
  obtain ⟨Q, _, _, _, ξA, hQ, hξA, hcard⟩ :=
    hBE G.E htriv (max Cardinal.aleph0 (Cardinal.mk L))
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  set ξ : G.E →+* Q := (ξA : G.E →+* Q) with hξdef
  have hξ : ∀ x, ‖ξ x‖ = ‖x‖ := hξA
  have hξk : ∀ c : k, ξ (G.ψ (algebraMap P G.O (algebraMap k P c))) = algebraMap k Q c :=
    fun c => ξA.commutes c
  set i : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hidef
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    rw [hidef, RingHom.comp_apply, RingHom.comp_apply, hξ, hψC]
  let iA : P →ₐ[k] Q := { i with commutes' := hξk }
  have hctr := hfib.ctr
  set Φ₁ := genericTaylorMap hj G η Φ hctr ξ hξk hac with hΦ₁
  let η₁ : L →ₐ[k] Q :=
    { (constantCoeff : MvPowerSeries (Fin n) Q →+* Q).comp Φ₁.toRingHom with
      commutes' := fun c => by
        show constantCoeff (Φ₁ (algebraMap k L c)) = _
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  have hη₁ : ∀ h, η₁ h = constantCoeff (Φ₁ h) := fun h => rfl
  have hη₁n : ∀ h, ‖η₁ h‖ = ‖η h‖ := fun h => norm_constantCoeff_genericTaylorMap hj G η Φ hctr ξ hξk hξ hac h
  have hctr1 : IsContractingPolydisc ⊥ η₁ Φ₁ := by
    refine ⟨fun h => rfl, fun h I => ?_, fun x hx => ?_⟩
    · rw [hη₁n]; exact norm_coeff_genericTaylorMap_le hj G η Φ hctr ξ hξk hξ hac h I
    · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
      rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  set f0 : L →+* Q := i.comp (η : L →+* P) with hf0
  let e := RingEquiv.ofBijective f0.rangeRestrictField f0.rangeRestrictField_bijective
  have he : ∀ h, ((e h : f0.fieldRange) : Q) = i (η h) := fun h => rfl
  let σ : f0.fieldRange →+* Q := (η₁ : L →+* Q).comp (e.symm : f0.fieldRange →+* L)
  have hσ : ∀ x, ‖σ x‖ = ‖(x : Q)‖ := by
    intro x
    obtain ⟨h, rfl⟩ := e.surjective x
    show ‖η₁ (e.symm (e h))‖ = _
    rw [e.symm_apply_apply, he, hη₁n, hi]
  have hcardM : Cardinal.mk f0.fieldRange ≤ Cardinal.mk L :=
    Cardinal.mk_le_of_surjective f0.rangeRestrictField_bijective.2
  obtain ⟨g, hgiso, hgσ⟩ := hU Q ⟨hQ.ac, hQ.sph, hQ.onto⟩ f0.fieldRange σ hσ
    (Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) hcard,
      lt_of_le_of_lt (hcardM.trans (le_max_right _ _)) hcard⟩)
  have hgη : ∀ h, g (i (η h)) = η₁ h := by
    intro h
    have := hgσ (e h)
    rw [he] at this
    rw [this]
    show η₁ (e.symm (e h)) = _
    rw [e.symm_apply_apply]
  have hgk : ∀ c : k, g (algebraMap k Q c) = algebraMap k Q c := by
    intro c
    have h1 : algebraMap k Q c = i (η (algebraMap k L c)) := by
      rw [AlgHom.commutes]; exact (hξk c).symm
    conv_lhs => rw [h1]
    rw [hgη, AlgHom.commutes]
  let gA : Q ≃ₐ[k] Q := { g with commutes' := hgk }
  let i' : P →ₐ[k] Q := (gA : Q →ₐ[k] Q).comp iA
  have hi' : IsIsometric (i' : P → Q) := fun x => by
    show ‖g (i x)‖ = ‖x‖
    rw [hgiso, hi]
  have hη₁eq : i'.comp η = η₁ := AlgHom.ext fun h => hgη h
  obtain ⟨Ψ, hΨeq, hΨfib⟩ := (hV L P n ⊥ t' η Φ hP hsep hfib hSm).1 Q i' hi'
  rw [hη₁eq] at hΨfib
  have hSm₁ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η₁) := by
    rw [← hη₁eq]; exact Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η i' hi' hSm
  have hVQ := (hV L Q n ⊥ t' η₁ Ψ hQ hsep hΨfib hSm₁).2.2.1 Φ₁ hctr1
  have hlinΨ : ‖jacobianAtOrigin (fun a => Ψ (t' a))‖ = ‖jacobianAtOrigin (fun a => Φ (t' a))‖ := by
    have : (fun a => Ψ (t' a)) = fun a => map (i' : P →+* Q) (Φ (t' a)) := funext fun a => hΨeq _
    rw [this, GenericTaylorFiberSystem.jacobianAtOrigin_map]
    exact hi' _
  have hge := norm_jacobianAtOrigin_le_genericTaylorMap hj G η Φ hctr ξ hξk hξ hac t'
  have hΦ₁fib : IsFiberSystem ⊥ t' η₁ Φ₁ := hVQ.2 (by rw [hlinΨ]; exact hge)
  have hctrΨ : IsContractingPolydisc ⊥ ((AlgHom.id k Q).comp η₁) Ψ := by
    rw [AlgHom.id_comp]; exact hΨfib.ctr
  obtain ⟨τ, hτ, hτeq⟩ := hΦ₁fib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n) Ψ hctrΨ
  have hτeq' : ∀ h, Ψ h = subst τ (Φ₁ h) := by
    intro h
    rw [hτeq h]
    congr 1
  have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hlinτ : ‖jacobianAtOrigin τ‖ = 1 := by
    have h1 : jacobianAtOrigin (fun a => Ψ (t' a)) = jacobianAtOrigin (fun a => Φ₁ (t' a)) * jacobianAtOrigin τ := by
      rw [← GenericTaylorFiberSystem.jacobianAtOrigin_subst hτ0]
      congr 1; funext a; exact hτeq' _
    have hne : jacobianAtOrigin (fun a => Ψ (t' a)) ≠ 0 := hΨfib.et
    have hpos : 0 < ‖jacobianAtOrigin (fun a => Ψ (t' a))‖ := norm_pos_iff.2 hne
    have hle1 : ‖jacobianAtOrigin τ‖ ≤ 1 := norm_det_le_one_of_norm_le_one _ fun a b => (hτ a).1 _
    have hle2 := hVQ.1
    rw [h1, norm_mul] at hpos
    have h3 : ‖jacobianAtOrigin (fun a => Ψ (t' a))‖ = ‖jacobianAtOrigin (fun a => Φ₁ (t' a))‖ * ‖jacobianAtOrigin τ‖ := by rw [h1, norm_mul]
    have h4 : 0 < ‖jacobianAtOrigin (fun a => Φ₁ (t' a))‖ := by
      rcases (norm_nonneg (jacobianAtOrigin fun a => Φ₁ (t' a))).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    nlinarith [norm_nonneg (jacobianAtOrigin τ)]
  set β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map ξ (G.taylor (G.ψ (β m))) with hβ'
  have hβ'b : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) := fun m => ⟨‖G.ψ (β m)‖, fun J => by
    rw [hβ', coeff_map, hξ]; exact G.norm_coeff_taylor_le _ _⟩
  have hΦ₁b : ∀ m, Φ₁ (b m) = rename (baseEmbedding hj) (β' m) := by
    intro m
    rw [hΦ₁, genericTaylorMap_rename hj G η Φ hctr ξ hξk hac (b m) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β m).2 (hβ m)]
  have hΨb : ∀ m, Ψ (b m) = rename (baseEmbedding hj) (map (i' : P →+* Q) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    intro m; rw [hΨeq, hβ, rename_map]
  have hcmp : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (rename (baseEmbedding hj) (β' m)) =
      rename (baseEmbedding hj) (map (i' : P →+* Q) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    intro m
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, ← hΦ₁b, ← hτeq', hΨb]
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun l => killCompl (baseEmbedding hj) (τ (baseEmbedding hj l)) with hτ'
  set T : Matrix (Fin n) (Fin n) Q := Matrix.of fun l c => coeff (Finsupp.single c 1) (τ l) with hT
  have hTint : ∀ l c, ‖T l c‖ ≤ 1 := fun l c => (hτ l).1 _
  have hdT : ‖T.det‖ = 1 := hlinτ
  set Dβ : Matrix (Fin j) (Fin j) P :=
    Matrix.of fun m l => coeff (Finsupp.single l 1) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hDβ
  set A : Matrix (Fin j) (Fin j) Q :=
    Matrix.of fun m l => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ (baseEmbedding hj m))) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β' m)) with hA
  set B : Matrix (Fin j) (Fin j) Q :=
    Matrix.of fun m l => (i' : P →+* Q) (coeff (Finsupp.single l 1) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) with hB
  have hBdet : B.det = (i' : P →+* Q) Dβ.det := by
    rw [RingHom.map_det]; rfl
  have hBne : B.det ≠ 0 := by rw [hBdet]; exact (map_ne_zero _).2 hlin
  have H : ∀ m (c : Fin n), ∑ l, A m l * T (baseEmbedding hj l) c =
      if h : (c : ℕ) < j then B m ⟨c, h⟩ else 0 := by
    intro m c
    have h1 := coeff_single_one_comp_rename hj τ (fun l => (hτ l).1)
      (fun l => by rw [hτ0, norm_zero]; exact zero_lt_one) (hβ'b m) c
    rw [hcmp m, coeff_single_rename_baseEmbedding] at h1
    simp only [hA, hT, Matrix.of_apply]
    rw [← h1]
    simp only [hB, Matrix.of_apply]
    split_ifs <;> simp [coeff_map]
  obtain ⟨hu, -⟩ := det_mul_det_submatrix_eq_of_block_triangular hj A B T hTint hdT hBne H
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ξ, g, τ', hQ, hξ, fun m => ?_,
    hgiso, ⟨fun l => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_, fun δ hδ => absurd hδ (Set.notMem_empty _),
    fun δ hδ => absurd hδ (Set.notMem_empty _)⟩
  · rw [hτ', constantCoeff_killCompl, hτ0]
  · rw [hτ', coeff_killCompl]; exact (hτ _).1 _
  · rw [hτ', constantCoeff_killCompl, hτ0, norm_zero]; exact zero_lt_one
  · rw [constantCoeff_jacobian]
    convert hu using 3
    ext a' b'
    simp only [Matrix.of_apply, Matrix.submatrix_apply, hT, hτ']
    exact coeff_single_killCompl_baseEmbedding hj _ _
  · have := congrArg (killCompl (baseEmbedding hj)) (hcmp m)
    rw [killCompl_comp_rename, killCompl_rename] at this
    rw [this]
    ext J
    simp only [coeff_map]
    rfl

end
end Desingularization.LogResolution.FiberSystems.GenericTaylorMap
