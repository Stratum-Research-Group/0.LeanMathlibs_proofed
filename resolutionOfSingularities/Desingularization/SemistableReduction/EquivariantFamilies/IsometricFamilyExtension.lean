import Desingularization.SemistableReduction.EquivariantFamilies.ShiftActionExtension
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem isNear_of_eq {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P = Q) :
    IsNear P Q := ⟨0, zero_lt_one, fun f => by simp [h]⟩

theorem exists_isometricFamily_extending_shiftAction (hBig : LargeField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hHenselizationIsImmediateIdempotent : ImmediateExtensions.HenselizationIsImmediateIdempotent k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (hHF : LocalMonomialization.HenselizationProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ))) (hPS : Charts.ExistsUniquePointOfCoordinates k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)))
    (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (htriv : ∀ c : k, ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ ≤ 1)
    {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (j : Fin Ch.c)
    {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)} (hstd : Ch.IsStandardEtale θ G)
    {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1) (hgood : ClosedDiscShiftsSameGraded Ch j r)
    (hne : ∀ P b Q, IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P ![b] (fun _ => r) →
      IsTranslate Ch j P b Q → ¬ IsNear P Q)
    {N : ℕ} (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (j₀ : Fin N) (ha : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    {u : Desingularization.AbsorbingWords.RealHahnSeries κ} (hu : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinTuple (K ⊔ k⟮u⟯) a) < Cardinal.aleph0)
    (hfin' : Algebra.trdeg k (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) < Cardinal.aleph0) :
    ∃ (Φ : IsometricFamily (K ⊔ k⟮u⟯) a) (_ : AdditiveActionData Φ j₀), Φ.IsGroupLaw ∧ Φ.IsGradedTrivial ∧ Φ.g u = u ∧
      (∀ i, Φ.g (Ch.coordinates i) = Ch.coordinates i + if i = Sum.inr (Sum.inl j) then u * a j₀ else 0) ∧
      ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
        Φ.g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
          (1 * a j₀) x := by
  have H : ShiftHypotheses Ch j r u := ⟨hgood, isGaussTuple_of_le (le_adjoinTuple K a) hu, hr0, hr1, hPS⟩
  have hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution (ValuationIntegerPolynomialRing K u) (Desingularization.AbsorbingWords.RealHahnSeries κ) (maxIdealPolynomial K u) := hB.1 _ _ _
  have hO : Desingularization.HenselianFunctions.HenselianFunctionOverconvergence.{u} := Desingularization.HenselianFunctions.henselianFunctionOverconvergence_of_closureProperties hB
  obtain ⟨b0, hb0⟩ := hBig.gauss (K ⊔ k⟮u⟯) hfin' 1 (fun _ => 1) (fun _ => one_pos)
  have hgp : ∃ s₀ : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ,
      Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (valuationAdjoin K u).integer) s₀ :=
    ⟨b0, isGaussPoint_of_isGaussTuple_one hb0⟩
  obtain ⟨g, hg1, hga, hgh, hgK, hgsK⟩ := exists_algEquiv_extending_shiftAction (Ch := Ch) (j := j) hBig hHenselizationIsImmediateIdempotent hHF H htriv hstd hS ha hu
    hfin j₀
  let ℓ := shiftHenselianPointAction hO hgp H 1 (Or.inl rfl) htriv hstd hS
  let ℓi := shiftHenselianPointAction hO hgp H (-1) (Or.inr rfl) htriv hstd hS
  have hℓ : ∀ P s, ℓ.act P s = shiftAction (C := Ch) (j := j) (r := r) P (1 * s 0) := fun _ _ => rfl
  have hℓi : ∀ P s, ℓi.act P s = shiftAction (C := Ch) (j := j) (r := r) P (-1 * s 0) := fun _ _ => rfl
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have n1 : ∀ {s : Desingularization.AbsorbingWords.RealHahnSeries κ}, ‖s‖ ≤ 1 → ‖(1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * s‖ ≤ 1 := fun h => by rwa [one_mul]
  have n2 : ∀ {s : Desingularization.AbsorbingWords.RealHahnSeries κ}, ‖s‖ ≤ 1 → ‖(-1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * s‖ ≤ 1 := fun h => by
    rwa [norm_mul, norm_neg, norm_one, one_mul]
  let Φ : IsometricFamily (K ⊔ k⟮u⟯) a := ⟨g, hg1, hga, hgh⟩
  have hmv : ∀ b a' (Q Q' : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
      Φ.Moves b a' Q Q' → Q' = (if b then ℓ else ℓi).act Q ![a' j₀] := by
    rintro b a' Q Q' ⟨J, hJ1, hJ2, hJ3, hJ4⟩
    have hJc : (J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val = Q :=
      AlgHom.ext hJ2
    cases b
    · have e := shiftAction_algEquiv_comp (C := Ch) (j := j) (r := r) H isPointOverValuation_val (n2 haj.le) J hJ1
      rw [hJc, map_mul, map_neg, map_one, hJ3] at e
      refine AlgHom.ext fun f => ?_
      rw [hJ4]
      show J (g.symm f) = shiftAction (C := Ch) (j := j) (r := r) Q (-1 * a' j₀) f
      rw [e, hgsK f]
      rfl
    · have e := shiftAction_algEquiv_comp (C := Ch) (j := j) (r := r) H isPointOverValuation_val (n1 haj.le) J hJ1
      rw [hJc, map_mul, map_one, hJ3] at e
      refine AlgHom.ext fun f => ?_
      rw [hJ4]
      show J (g f) = shiftAction (C := Ch) (j := j) (r := r) Q (1 * a' j₀) f
      rw [e, hgK f]
      rfl
  have hgr : PreservesSameGraded ℓ := fun P s hP hs => sameGraded_shiftAction H hP (n1 (hs 0))
  have hinv : IsInverseAction ℓ ℓi := fun P s hP hs => by
    refine ⟨?_, ?_⟩
    · rw [hℓi, hℓ, shiftAction_shiftAction H hP (n2 (hs 0)) (n1 (hs 0)),
        show (-1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * s 0 + 1 * s 0 = 0 by ring, shiftAction_zero H hP]
    · rw [hℓ, hℓi, shiftAction_shiftAction H hP (n1 (hs 0)) (n2 (hs 0)),
        show (1 : Desingularization.AbsorbingWords.RealHahnSeries κ) * s 0 + -1 * s 0 = 0 by ring, shiftAction_zero H hP]
  have hadd : ∀ (P : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s t : Desingularization.AbsorbingWords.RealHahnSeries κ),
      IsOverValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      IsNear (ℓ.act (ℓ.act P ![t]) ![s]) (ℓ.act P ![s + t]) := fun P s t hP hs ht => by
    refine isNear_of_eq ?_
    rw [hℓ, hℓ, hℓ]
    simp only [Matrix.cons_val_zero]
    rw [shiftAction_shiftAction H (isPointOverValuation_restrict_iff_norm_eq.2 (isOverValuation_iff_norm_eq.1 hP)) (n1 hs) (n1 ht)]
    congr 1; ring
  have hne' : ¬ IsNear (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
      (ℓ.act (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val ![a j₀]) := by
    rintro ⟨θ', hθ', hN⟩
    have hsh := (isShiftFixingGenerator_shiftAction_and_sameGraded (C := Ch) (j := j) (r := r) H isPointOverValuation_val (n1 haj.le)).1.1
    have e1 : ((K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val).comp
        (IntermediateField.inclusion (le_sup_adjoin u)) = K.val :=
      AlgHom.ext fun x => by simp [IntermediateField.coe_inclusion]
    have e2 : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val ⟨u, mem_sup_adjoin u⟩ * (1 * a j₀) = u * a j₀ := by
      simp
    rw [e1, e2] at hsh
    refine hne K.val (u * a j₀) _ (isOverValuation_iff_norm_eq.2 fun _ => rfl)
      (isGaussTuple_mul_of_norm_eq_one (le_adjoinTuple K a) (mem_adjoinTuple K a j₀) haj hu) hsh ⟨θ', hθ', fun f => ?_⟩
    have := hN (IntermediateField.inclusion (le_sup_adjoin u) f)
    simpa [hℓ, IntermediateField.coe_inclusion] using this
  have hnorm2 : ∀ (a' a'' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ),
      IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val (Fin.append a' a'') 1 →
      ‖a' j₀‖ ≤ 1 ∧ ‖a'' j₀‖ ≤ 1 := fun a' a'' hG => by
    have h1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 (Fin.castAdd N j₀))
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 (Fin.natAdd N j₀))
    simp only [Fin.append_left, Fin.append_right, normValuation_apply, coe_nnnorm, Pi.one_apply,
      NNReal.coe_one] at h1 h2
    exact ⟨h1.le, h2.le⟩
  have hgrp : Φ.IsGroupLaw := by
    refine ⟨0, fun _ => by simp, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
    obtain ⟨ha', ha''⟩ := hnorm2 a' a'' hG
    have e1 := hmv true a' _ Q₁ h1
    have e2 := hmv true a'' Q₁ Q₂ h2
    have e3 := hmv true _ _ Q₃ h3
    simp only [↓reduceIte, hℓ, Matrix.cons_val_zero] at e1 e2 e3
    refine isNear_of_eq ?_
    rw [e2, e1, e3, shiftAction_shiftAction H isPointOverValuation_val (n1 ha'') (n1 ha')]
    congr 1
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, zero_mul, add_zero]
    ring
  have hgtr : Φ.IsGradedTrivial := fun f hf hf0 => by
    have h0 : (⟨f, hf⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) ≠ 0 := fun h =>
      hf0 (congrArg Subtype.val h)
    have := sameGraded_shiftAction (C := Ch) (j := j) (r := r) H isPointOverValuation_val (n1 haj.le) _ h0
    show ‖g f - f‖ < ‖f‖
    rw [show f = ((⟨f, hf⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) : Desingularization.AbsorbingWords.RealHahnSeries κ) from rfl, hgK]
    exact this
  have hgu : Φ.g u = u := by
    show g u = u
    have := hgK ⟨u, mem_sup_adjoin u⟩
    rw [shiftAction_apply_u H isPointOverValuation_val (n1 haj.le)] at this
    exact this
  have hgt : ∀ i, Φ.g (Ch.coordinates i) = Ch.coordinates i + if i = Sum.inr (Sum.inl j) then u * a j₀ else 0 := by
    intro i
    show g (Ch.coordinates i) = _
    have h1 := hgK ⟨Ch.coordinates i, coordinates_mem_sup_adjoin Ch u i⟩
    have h2 := (isShiftFixingGenerator_shiftAction_and_sameGraded (C := Ch) (j := j) (r := r) H isPointOverValuation_val (n1 haj.le)).1.1.2 i
      ⟨Ch.coordinates i, localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch i)⟩ rfl
    have e : IntermediateField.inclusion (le_sup_adjoin u) (⟨Ch.coordinates i, localRing_le_toSubalgebra Ch (coordinates_mem_localRing Ch i)⟩ : K) =
        (⟨Ch.coordinates i, coordinates_mem_sup_adjoin Ch u i⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) :=
      Subtype.ext (by simp [IntermediateField.coe_inclusion])
    simp only [AlgHom.comp_apply, e] at h2
    rw [show Ch.coordinates i = ((⟨Ch.coordinates i, coordinates_mem_sup_adjoin Ch u i⟩ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))) :
      Desingularization.AbsorbingWords.RealHahnSeries κ) from rfl, h1, h2]
    simp
  exact ⟨Φ, ⟨ℓ, ℓi, fun b a' Q Q' _ h => hmv b a' Q Q' h, hgr, hinv, hadd, hne'⟩, hgrp, hgtr, hgu, hgt,
    hgK⟩

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
