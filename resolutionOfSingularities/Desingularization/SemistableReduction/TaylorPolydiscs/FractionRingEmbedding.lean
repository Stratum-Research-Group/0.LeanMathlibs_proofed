import Desingularization.SemistableReduction.TaylorPolydiscs.LinearIndependenceOverPolynomials
open scoped Cardinal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

lemma algebraMap_fractionRing_eq_algebraMap_C (c : P) : algebraMap P (FractionRing (MvPowerSeries (Fin m) P)) c =
    algebraMap (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P)) (C c) := by
  rw [IsScalarTower.algebraMap_apply P (MvPowerSeries (Fin m) P)]
  congr 1

noncomputable def toFractionRing (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) :
    L →+* FractionRing (MvPowerSeries (Fin m) P) :=
  (algebraMap (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P))).comp Ψ.toRingHom

lemma toFractionRing_apply (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (t : L) :
    toFractionRing Ψ t = algebraMap (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P)) (Ψ t) :=
  rfl

lemma toFractionRing_algebraMap_of_constant {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hcst : ∀ b ∈ B, Ψ b = C (η b)) (b : B) :
    toFractionRing Ψ (algebraMap B L b) = algebraMap P (FractionRing (MvPowerSeries (Fin m) P)) (η b) := by
  rw [toFractionRing_apply, algebraMap_fractionRing_eq_algebraMap_C]
  congr 1
  exact hcst b b.2

lemma toFractionRing_mem_adjoin {B : IntermediateField k L} {η : L →ₐ[k] P}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hcst : ∀ b ∈ B, Ψ b = C (η b)) (T : Finset L)
    (hT : IsLocalization ((IsUnit.submonoid L).comap
      (algebraMap (Algebra.adjoin B (T : Set L)) L)) L) (t : L) :
    toFractionRing Ψ t ∈ IntermediateField.adjoin P (toFractionRing Ψ '' (T : Set L)) := by
  set FG := IntermediateField.adjoin P (toFractionRing Ψ '' (T : Set L))
  have hA : ∀ a ∈ Algebra.adjoin B (T : Set L), toFractionRing Ψ a ∈ FG := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap r => rw [toFractionRing_algebraMap_of_constant hcst]; exact FG.algebraMap_mem _
    | add x y _ _ h1 h2 => rw [map_add]; exact FG.add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [map_mul]; exact FG.mul_mem h1 h2
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective
    ((IsUnit.submonoid L).comap (algebraMap (Algebra.adjoin B (T : Set L)) L)) t
  have hspec := IsLocalization.mk'_spec L a s
  simp only at hs
  rw [hs] at hspec
  have hs0 : ((s : Algebra.adjoin B (T : Set L)) : L) ≠ 0 := (s.2 : IsUnit _).ne_zero
  have ht : t = (a : L) / (s : L) := by
    rw [eq_div_iff hs0]; exact hspec
  rw [ht, map_div₀]
  exact FG.div_mem (hA _ a.2) (hA _ (s : Algebra.adjoin B (T : Set L)).2)

lemma isIntegral_toFractionRing {B : IntermediateField k L} {η : L →ₐ[k] P} {y : Fin m → L}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hcst : ∀ b ∈ B, Ψ b = C (η b)) (hsep : IsSeparatingTranscendenceBasisOver B y)
    (t : L) : IsIntegral (IntermediateField.adjoin P (Set.range (fun i => toFractionRing Ψ (y i))))
      (toFractionRing Ψ t) := by
  set FY := IntermediateField.adjoin P (Set.range (fun i => toFractionRing Ψ (y i)))
  set M := IntermediateField.adjoin B (Set.range y)
  let Ms : Subfield L := FY.toSubfield.comap (toFractionRing Ψ)
  let MI : IntermediateField B L := Ms.toIntermediateField (fun b => by
    show toFractionRing Ψ (algebraMap B L b) ∈ FY
    rw [toFractionRing_algebraMap_of_constant hcst]; exact FY.algebraMap_mem _)
  have hle : M ≤ MI := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  let φ : M →+* FY := RingHom.codRestrict ((toFractionRing Ψ).comp (algebraMap M L)) FY
    (fun x => hle x.2)
  have hcomp : (algebraMap FY _).comp φ = (toFractionRing Ψ).comp (algebraMap M L) := RingHom.ext fun x => rfl
  exact IsIntegral.map_of_comp_eq φ (toFractionRing Ψ) hcomp (hsep.2 t).isIntegral

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}

lemma exists_eq_div_aeval_of_mem_adjoin {E : Type*} [Field E] [Algebra P E] (ξE : Fin m → E) (w : E)
    (hw : w ∈ IntermediateField.adjoin P (Set.range ξE)) :
    ∃ A D : MvPolynomial (Fin m) P, MvPolynomial.aeval ξE D ≠ 0 ∧
      w = MvPolynomial.aeval ξE A / MvPolynomial.aeval ξE D := by
  obtain ⟨a, ha, d, hd, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hw
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hd
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨D, rfl⟩ := hd
  by_cases h0 : MvPolynomial.aeval ξE D = 0
  · exact ⟨0, 1, by simp, by simp [h0]⟩
  · exact ⟨A, D, h0, rfl⟩

set_option maxHeartbeats 800000 in
theorem exists_bound_linearIndependentOverPolynomials_tensorSpan {B : IntermediateField k L} {η : L →ₐ[k] P} {y : Fin m → L}
    {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} (hcst : ∀ b ∈ B, Ψ b = C (η b)) (hsep : IsSeparatingTranscendenceBasisOver B y)
    (hess : Algebra.EssFiniteType B L) (ξ : Fin m → MvPowerSeries (Fin m) P)
    (hξ : ∀ i, ξ i ∈ tensorSpan Ψ) (hξi : AlgebraicIndependent P ξ) :
    ∃ D : ℕ, ∀ r (z : Fin r → MvPowerSeries (Fin m) P), (∀ i, z i ∈ tensorSpan Ψ) →
      LinearIndependentOverPolynomials (F := P) ξ z → r ≤ D := by
  classical
  obtain ⟨T, hT⟩ := hess.cond
  set j := algebraMap (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P)) with hj
  set Y : Set (FractionRing (MvPowerSeries (Fin m) P)) := Set.range (fun i => toFractionRing Ψ (y i))
  set Ξ : Set (FractionRing (MvPowerSeries (Fin m) P)) := Set.range (fun i => j (ξ i))
  set G : Set (FractionRing (MvPowerSeries (Fin m) P)) := toFractionRing Ψ '' (T : Set L)
  set FY := IntermediateField.adjoin P Y
  set E := IntermediateField.adjoin P (Y ∪ Ξ ∪ G) with hE
  have hspan : ∀ F : IntermediateField P (FractionRing (MvPowerSeries (Fin m) P)),
      (∀ t, toFractionRing Ψ t ∈ F) → ∀ x ∈ tensorSpan Ψ, j x ∈ F := by
    intro F hF x hx
    induction hx using Submodule.span_induction with
    | mem x hx0 => obtain ⟨a, rfl⟩ := hx0; exact hF a
    | zero => rw [map_zero]; exact F.zero_mem
    | add x z _ _ h1 h2 => rw [map_add]; exact F.add_mem h1 h2
    | smul c x _ h1 =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      exact F.mul_mem (F.algebraMap_mem c) h1
  have hGE : ∀ t, toFractionRing Ψ t ∈ E := fun t =>
    IntermediateField.adjoin.mono P G _ (fun x hx => Or.inr hx) (toFractionRing_mem_adjoin hcst T hT t)
  set AC := (algebraicClosure FY (FractionRing (MvPowerSeries (Fin m) P))).restrictScalars P
  have hAC : ∀ t, toFractionRing Ψ t ∈ AC := fun t =>
    (IntermediateField.mem_restrictScalars P).2 (mem_algebraicClosure_iff'.2 (isIntegral_toFractionRing hcst hsep t))
  have hEAC : E ≤ AC := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨t, _, rfl⟩)
    · exact hAC _
    · exact hspan AC hAC _ (hξ i)
    · exact hAC _
  let yE : Fin m → E := fun i => ⟨toFractionRing Ψ (y i), IntermediateField.subset_adjoin _ _
    (Or.inl (Or.inl ⟨i, rfl⟩))⟩
  let ξE : Fin m → E := fun i => ⟨j (ξ i), IntermediateField.subset_adjoin _ _
    (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  set FYE := IntermediateField.adjoin P (Set.range yE)
  have hmap : FYE.map E.val = FY := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  let e : FYE ≃ₐ[P] FY := (IntermediateField.equivMap FYE E.val).trans
    (IntermediateField.equivOfEq hmap)
  let gE : E →+* FractionRing (MvPowerSeries (Fin m) P) := E.val.toRingHom
  have hcomp : (algebraMap FY (FractionRing (MvPowerSeries (Fin m) P))).comp (e : FYE →+* FY) =
      gE.comp (algebraMap FYE E) :=
    RingHom.ext fun z => rfl
  have halgE : Algebra.IsAlgebraic FYE E := by
    constructor; intro x
    refine (isAlgebraic_ringHom_iff_of_comp_eq e gE E.val.injective hcomp).1 ?_
    exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars P).1 (hEAC x.2))
  have halgE' : Algebra.IsAlgebraic (Algebra.adjoin P (Set.range yE)) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_top (F := P) (s := Set.range yE) (S := E)).1 halgE
  have htr : Algebra.trdeg P E ≤ m := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk P (Set.range yE)).trans ?_
    simpa using Cardinal.mk_range_le_lift (f := yE)
  have hξE : AlgebraicIndependent P ξE := by
    have h1 : AlgebraicIndependent P (fun i => j (ξ i)) :=
      hξi.map' (f := IsScalarTower.toAlgHom P (MvPowerSeries (Fin m) P)
        (FractionRing (MvPowerSeries (Fin m) P))) (IsFractionRing.injective _ _)
    exact AlgebraicIndependent.of_comp E.val h1
  have hb : IsTranscendenceBasis P ξE :=
    hξE.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using htr)
  set F0 := IntermediateField.adjoin P (Set.range ξE)
  have hF0 : Algebra.IsAlgebraic F0 E := hb.isAlgebraic_field
  set S' : Set E := Subtype.val ⁻¹' (Y ∪ Ξ ∪ G)
  have hfin : (Y ∪ Ξ ∪ G).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union ((T.finite_toSet).image _)
  have hfin' : S'.Finite := hfin.preimage Subtype.val_injective.injOn
  have : Finite S' := hfin'.to_subtype
  have htop : IntermediateField.adjoin F0 S' = ⊤ := by
    rw [eq_top_iff]; intro x _
    have himg : E.val '' S' = Y ∪ Ξ ∪ G := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz; exact ⟨⟨z, IntermediateField.subset_adjoin _ _ hz⟩, hz, rfl⟩
    have hx : (x : FractionRing (MvPowerSeries (Fin m) P)) ∈
        (IntermediateField.adjoin P S').map E.val := by
      rw [IntermediateField.adjoin_map, himg]; exact x.2
    obtain ⟨x', hx', hxx⟩ := hx
    have : x' = x := Subtype.ext hxx
    subst this
    have hle : IntermediateField.adjoin P S' ≤ (IntermediateField.adjoin F0 S').restrictScalars P :=
      IntermediateField.adjoin_le_iff.2 (fun w hw =>
        (IntermediateField.mem_restrictScalars P).2 (IntermediateField.subset_adjoin F0 S' hw))
    exact hle hx'
  have fd : FiniteDimensional F0 (IntermediateField.adjoin F0 S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (hF0.isAlgebraic x).isIntegral)
  rw [htop] at fd
  have fdE : FiniteDimensional F0 E :=
    LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
  refine ⟨Module.finrank F0 E, fun r z hz hind => ?_⟩
  let zE : Fin r → E := fun i => ⟨j (z i), hspan E hGE (z i) (hz i)⟩
  suffices hli : LinearIndependent F0 zE by simpa using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose A Dp hD hw using fun i => exists_eq_div_aeval_of_mem_adjoin ξE (g i : E) (g i).2
  set Q : Fin r → MvPolynomial (Fin m) P := fun i => A i * ∏ l ∈ Finset.univ.erase i, Dp l
  have hQE : ∑ i, MvPolynomial.aeval ξE (Q i) * zE i = 0 := by
    have h1 : ∑ i, MvPolynomial.aeval ξE (Q i) * zE i =
        (∏ l, MvPolynomial.aeval ξE (Dp l)) * ∑ i, (g i : E) * zE i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw i, ← Finset.mul_prod_erase Finset.univ (fun l => MvPolynomial.aeval ξE (Dp l))
        (Finset.mem_univ i)]
      simp only [Q, map_mul, map_prod]
      field_simp [hD i]
    have h2 : ∑ i, (g i : E) * zE i = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_; rfl
    rw [h1, h2, mul_zero]
  have hQ : ∑ i, MvPolynomial.aeval ξ (Q i) * z i = 0 := by
    apply IsFractionRing.injective (MvPowerSeries (Fin m) P) (FractionRing (MvPowerSeries (Fin m) P))
    have := congrArg E.val hQE
    rw [map_zero] at this ⊢
    rw [← this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := map_aeval_eq_aeval_comp (IsScalarTower.toAlgHom P (MvPowerSeries (Fin m) P)
        (FractionRing (MvPowerSeries (Fin m) P))) ξ (Q i)
    have e2 := map_aeval_eq_aeval_comp E.val ξE (Q i)
    simp only [IsScalarTower.coe_toAlgHom'] at e1
    calc j (MvPolynomial.aeval ξ (Q i) * z i) = j (MvPolynomial.aeval ξ (Q i)) * j (z i) :=
          map_mul _ _ _
      _ = E.val (MvPolynomial.aeval ξE (Q i)) * E.val (zE i) := by rw [e1, e2]; rfl
      _ = E.val (MvPolynomial.aeval ξE (Q i) * zE i) := (map_mul _ _ _).symm
  intro i
  have hQi := hind Q hQ i
  have h3 : MvPolynomial.aeval ξE (A i) * ∏ l ∈ Finset.univ.erase i, MvPolynomial.aeval ξE (Dp l) = 0 := by
    have := congrArg (MvPolynomial.aeval ξE) hQi
    simpa [Q, map_mul, map_prod] using this
  have hprod : ∏ l ∈ Finset.univ.erase i, MvPolynomial.aeval ξE (Dp l) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => hD l
  have hA0 : MvPolynomial.aeval ξE (A i) = 0 := (mul_eq_zero.1 h3).resolve_right hprod
  apply Subtype.ext
  rw [hw i, hA0, zero_div]; rfl

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
