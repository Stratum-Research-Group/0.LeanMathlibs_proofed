import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorCokernel
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.GaussNorm
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LargeGroupActions.LargeAction
open scoped Cardinal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.GeometricFields

theorem exists_valued_extension_of_le {k E κ₀ κ₁ T : Type u} [Field k] [NormedField E] [IsUltrametricDist E] [Algebra k E]
    {p : ℕ} [Fact p.Prime] [CharP E p] [Field κ₀] [IsAlgClosed κ₀] [CharP κ₀ p] [Field κ₁]
    [IsAlgClosed κ₁] [Algebra κ₀ κ₁] (hU : universalEmbedding.{u}) (c : Cardinal.{u}) (x : T → κ₁)
    (hx : AlgebraicIndependent κ₀ x) (hT : ℵ₀ < #T) (h0 : ℵ₀ < #(residue (HahnSeriesField κ₀)))
    (hE : #E < #(residue (HahnSeriesField κ₀))) (hc : c < #(residue (HahnSeriesField κ₁))) :
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (i : E →ₐ[k] Q),
      LargeAction k Q ∧ iso i ∧ c < #(residue Q) := by
  classical
  obtain ⟨hac₀, hsph₀, hon₀⟩ := isSphericallyComplete_of_isAlgClosed κ₀
  obtain ⟨hac₁, hsph₁, hon₁⟩ := isSphericallyComplete_of_isAlgClosed κ₁
  let v0 : AbsoluteValue (ULift.{u} (ZMod p)) ℝ := AbsoluteValue.trivial
  let iM : WithAbs v0 →+* HahnSeriesField κ₀ := ((HahnSeriesField.CoefficientField.comp (ZMod.castHom (dvd_refl p) κ₀)).comp
    ULift.ringEquiv.toRingHom).comp (WithAbs.equiv v0).toRingHom
  let jM : WithAbs v0 →+* E := ((ZMod.castHom (dvd_refl p) E).comp ULift.ringEquiv.toRingHom).comp
    (WithAbs.equiv v0).toRingHom
  have hv0 : ∀ x : WithAbs v0, ‖x‖ = if (WithAbs.equiv v0 x).down = 0 then 0 else 1 := fun x => by
    rw [WithAbs.norm_eq_apply_ofAbs]
    show (if _ = 0 then 0 else 1) = _
    simp only [ULift.ext_iff, ULift.zero_down]
    rfl
  have hiM : iso iM := fun x => by
    rw [hv0 x]
    show ‖HahnSeriesField.CoefficientField (ZMod.castHom (dvd_refl p) κ₀ (WithAbs.equiv v0 x).down)‖ = _
    split_ifs with h
    · rw [h, map_zero, map_zero, norm_zero]
    · exact HahnSeriesField.norm_C ((map_ne_zero _).2 h)
  have hjM : iso jM := fun x => by
    rw [hv0 x]
    show ‖ZMod.castHom (dvd_refl p) E (WithAbs.equiv v0 x).down‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ExtensionHypothesisCounterexample.norm_castHom_eq_one p h
  obtain ⟨ι₀, hι₀, -⟩ := hU (HahnSeriesField κ₀) ⟨hac₀, hsph₀, hon₀⟩ (WithAbs v0) E iM jM hiM hjM h0 hE
  let μ : HahnSeriesField κ₀ →+* HahnSeriesField κ₁ := HahnSeriesField.map (algebraMap κ₀ κ₁)
  let iR : E →+* HahnSeriesField κ₁ := μ.comp ι₀
  have hiR : ∀ x, ‖iR x‖ = ‖x‖ := fun x => by
    show ‖HahnSeriesField.map (algebraMap κ₀ κ₁) (ι₀ x)‖ = _
    rw [HahnSeriesField.norm_map, hι₀ x]
  letI alg : Algebra k (HahnSeriesField κ₁) := (iR.comp (algebraMap k E)).toAlgebra
  let iE : E →ₐ[k] HahnSeriesField κ₁ := { iR with commutes' := fun _ => rfl }
  refine ⟨HahnSeriesField κ₁, inferInstance, inferInstance, alg, iE, ⟨hac₁, hsph₁, hon₁, ?_⟩, hiR, hc⟩
  have hCinj : Function.Injective (fun t => HahnSeriesField.CoefficientField (x t)) :=
    (HahnSeriesField.CoefficientField (κ := κ₁)).injective.comp hx.injective
  refine ⟨Set.range (fun t => HahnSeriesField.CoefficientField (x t)), ?_, ?_, fun G d => ?_⟩
  · intro hcount
    have h1 : #(Set.range (fun t => HahnSeriesField.CoefficientField (x t))) ≤ ℵ₀ :=
      Cardinal.mk_le_aleph0_iff.2 hcount.to_subtype
    rw [Cardinal.mk_range_eq _ hCinj] at h1
    exact absurd hT (not_lt.2 h1)
  · rintro _ ⟨t, rfl⟩
    exact HahnSeriesField.norm_C (hx.ne_zero t)
  · let g : Set.range (fun t => HahnSeriesField.CoefficientField (x t)) → T := fun s => s.2.choose
    have hg : ∀ s, HahnSeriesField.CoefficientField (x (g s)) = s := fun s => s.2.choose_spec
    have hginj : Function.Injective g := fun s s' h => Subtype.ext (by rw [← hg s, ← hg s', h])
    let φ : k →+* HahnSeriesField κ₀ := ι₀.comp (algebraMap k E)
    have key := gaussNorm_le (x ∘ g) (hx.comp g hginj) (G.map φ) d
    rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at key
    have hval : (Subtype.val : Set.range (fun t => HahnSeriesField.CoefficientField (x t)) → HahnSeriesField κ₁) =
        fun s => HahnSeriesField.CoefficientField ((x ∘ g) s) := funext fun s => (hg s).symm
    rw [MvPolynomial.aeval_def, hval]
    show ‖μ (φ (G.coeff d))‖ ≤ ‖MvPolynomial.eval₂ (μ.comp φ) _ G‖
    rw [HahnSeriesField.norm_map]
    exact key

theorem exists_valued_extension {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hU : universalEmbedding.{u}) :
    largeExtension k := by
  classical
  intro E _ _ _ c
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let X := ULift.{u} ℕ ⊕ (E ⊕ Quotient.out c)
  let T := Set X
  let A₀ := MvPolynomial T (ZMod p)
  let κ₀ := AlgebraicClosure (FractionRing A₀)
  let f₀ : A₀ →ₐ[ZMod p] κ₀ := (IsScalarTower.toAlgHom (ZMod p) (FractionRing A₀) κ₀).comp
    (IsScalarTower.toAlgHom (ZMod p) A₀ (FractionRing A₀))
  have hf₀ : Function.Injective f₀ := (algebraMap (FractionRing A₀) κ₀).injective.comp
    (IsFractionRing.injective A₀ (FractionRing A₀))
  have hx₀ : AlgebraicIndependent (ZMod p) (f₀ ∘ MvPolynomial.X) :=
    (MvPolynomial.algebraicIndependent_X T (ZMod p)).map' hf₀
  have : CharP κ₀ p := charP_of_injective_algebraMap (algebraMap (ZMod p) κ₀).injective p
  let A₁ := MvPolynomial T κ₀
  let κ₁ := AlgebraicClosure (FractionRing A₁)
  let f₁ : A₁ →ₐ[κ₀] κ₁ := (IsScalarTower.toAlgHom κ₀ (FractionRing A₁) κ₁).comp
    (IsScalarTower.toAlgHom κ₀ A₁ (FractionRing A₁))
  have hf₁ : Function.Injective f₁ := (algebraMap (FractionRing A₁) κ₁).injective.comp
    (IsFractionRing.injective A₁ (FractionRing A₁))
  have hx₁ : AlgebraicIndependent κ₀ (f₁ ∘ MvPolynomial.X) :=
    (MvPolynomial.algebraicIndependent_X T κ₀).map' hf₁
  have hX0 : ℵ₀ ≤ #X := by
    have := Cardinal.mk_le_of_injective (Sum.inl_injective (α := ULift.{u} ℕ) (β := E ⊕ Quotient.out c))
    simpa using this
  have hXE : #E ≤ #X := Cardinal.mk_le_of_injective
    (Sum.inr_injective.comp Sum.inl_injective : Function.Injective
      (fun e : E => (Sum.inr (Sum.inl e) : X)))
  have hXc : c ≤ #X := by
    have := Cardinal.mk_le_of_injective (Sum.inr_injective.comp Sum.inr_injective :
      Function.Injective (fun e : Quotient.out c => (Sum.inr (Sum.inr e) : X)))
    rwa [Cardinal.mk_out] at this
  have hTX : #X < #T := by
    show #X < #(Set X)
    rw [Cardinal.mk_set]; exact Cardinal.cantor _
  have hbig₀ : #X < #(residue (HahnSeriesField κ₀)) :=
    hTX.trans_le ((Cardinal.mk_le_of_injective hx₀.injective).trans (card_le_card_residueField κ₀))
  have hbig₁ : #X < #(residue (HahnSeriesField κ₁)) :=
    hTX.trans_le ((Cardinal.mk_le_of_injective hx₁.injective).trans (card_le_card_residueField κ₁))
  exact exists_valued_extension_of_le hU c (f₁ ∘ MvPolynomial.X) hx₁ (hX0.trans_lt hTX) (hX0.trans_lt hbig₀)
    (hXE.trans_lt hbig₀) (hXc.trans_lt hbig₁)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
