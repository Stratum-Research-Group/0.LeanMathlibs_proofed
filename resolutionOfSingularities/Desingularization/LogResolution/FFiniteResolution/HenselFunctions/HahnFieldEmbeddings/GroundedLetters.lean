import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.InverseLetterPair
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.NiceBasePointsOfFiniteFibers
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationOver
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.LetterComposition
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.AdditiveActions Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u x

def ExistsExtensionWithGroundedLetters : Prop :=
  ∀ (k g K κ : Type u) [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
    [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType g K]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0), (∀ f, v f = v' f) →
    (∃ r : K, r ≠ 0 ∧ v' r < 1) → (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (I : Type x) (N n : ℕ) (E : I → Type u) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
      (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n), IsAttachedSystem T S →
      (∀ i, ∃ θ : ℝ, θ < 1 ∧ ∀ c : g,
        ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ ≤ θ) →
      (∀ i, (T i).HasHenselPresentationOver v' (algebraMap g K).fieldRange) → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀)
      (ρ ρi : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1), PreservesResidueClass ρ → PreservesResidueClass ρi →
      ρ.gr = (algebraMap g K).fieldRange → ρi.gr = (algebraMap g K).fieldRange →
      (∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → (T i₀).IsTransformedEmbedding b a' Q Q' →
        Q' = (if b then ρ else ρi).act Q ![a' j₀]) →
      ∀ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∀ ω : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
          (T i).IsTransformedEmbedding true a' Q Q' → Q' ω = Q ω * χ a') → (T i₀).Φ ((T i₀).ι ω) = (T i₀).ι ω →
      ∃ u h, ExtendsToOpenParameters S R sh u h ∧ HasPointLettersWithGround v' T i₀ S M u h ω (algebraMap g K).fieldRange

def FamiliesHaveHenselPresentation : Prop :=
  ∀ (k κ : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]
    (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsValuedFunctionFieldOverGround κg K →
    ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (Φ : AutomorphismFamily κg K a),
      (familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).HasHenselPresentationOver (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (groundComapSubfield κg K)

theorem existsInverseAdditiveLetterPair_of_familiesHaveHenselPresentation (hCommutingAction : ExistsAdditiveActionCommutingWithMoves.{u, u, 0}) (hL : LettersEquivariantLipschitzComposable.{u}) (hB : HahnFieldIsLargeComplete.{u}) (hS : ExistsExtensionWithGroundedLetters.{u, 0})
    (hP : FamiliesHaveHenselPresentation.{u}) : ExistsInverseAdditiveLetterPair.{u} := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K hValuedFunctionField _hFull N a hG n FF hGrp t₀ j₀ sd ω hωT hωs hωf
  obtain ⟨hBig, hcomp⟩ := hB k κ p hinf
  haveI := hcomp
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hGr := hValuedFunctionField.1
  obtain ⟨⟨A, hA⟩, hsm⟩ := id hGr
  have hle : ∀ c ∈ κg, c ∈ K := IsSmallFiniteTypeOverGround.mem_of_mem_ground hGr
  have hn : ∀ c ∈ κg, ‖c‖ ≤ 1 := IsSmallFiniteTypeOverGround.norm_le_one hGr
  obtain ⟨-, -, -, hkprime⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k (Desingularization.AbsorbingWords.RealHahnSeries κ)
  letI : Algebra k κg := RingHom.toAlgebra ((algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).codRestrict κg fun c => (bot_le : (⊥ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) ≤ κg) (hkprime c))
  letI : Algebra κg K := RingHom.toAlgebra
    { toFun := fun c => ⟨c, hle c c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower k κg K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hkg : ∀ c : k, ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c := fun _ => rfl
  have hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c := fun _ => rfl
  set ι₀ : κg →ₐ[k] κ := groundResidueMap hkg hn with hι₀
  have gK : HasResidueMap ι₀ (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) := hasResidueMap_val hkg hn hgK
  have hγ : IsFFiniteSubfield (groundComapSubfield κg K) := isFFiniteSubfield_groundComapSubfield (IsSmallFiniteTypeOverGround.isFFiniteSubfield hGr) hle
  have hγ1 : ∀ c ∈ groundComapSubfield κg K, Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K c ≤ 1 := fun c hc => by
    have := hn _ hc
    change ‖(c : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ≤ 1
    exact_mod_cast this
  have hroom := max_card_lt_card_of_isSmall hsm
  have hrange : (algebraMap κg K).fieldRange = groundComapSubfield κg K := by
    ext c
    constructor
    · rintro ⟨d, rfl⟩
      change ((algebraMap κg K d : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ κg
      rw [hgK]; exact d.2
    · intro hc
      exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  set E := RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) with hEdef
  set T : Fin n → Desingularization.AbsorbingWords.GaussFamily k E (normAbsoluteValue K) N := fun t => familyOnHenselization E coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG (FF t) with hTdef
  have hextE := exists_isometric_algEquiv_extend_of_dense hBig (IsSmall.adjoinTuple hsm a) (RelativeHenselization.le_sharpClosureIntermediateField (κ := κg) (L := adjoinTuple K a)) exists_mem_adjoin_norm_sub_lt
  have hTA : ∀ t {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → (FF t).MovesTo b a' Q Q' :=
    fun t _ _ _ _ h => movesTo_of_isTransformedEmbedding E coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG hextE h
  have hAT : ∀ t {b a' Q Q'}, (FF t).MovesTo b a' Q Q' → (T t).IsTransformedEmbedding b a' Q Q' :=
    fun t _ _ _ _ h => isTransformedEmbedding_of_movesTo E coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG h
  have hχT : ∀ f : K, ∀ t, (FF t).IsSemiInvariant (f : Desingularization.AbsorbingWords.RealHahnSeries κ) → ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K),
      ∀ a' Q', (T t).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a' :=
    fun f t hs => exists_mul_character_of_isSemiInvariant E coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG (FF t) hs
  have hΦT : ∀ f : K, (FF t₀).g f = f → (T t₀).Φ ((T t₀).ι f) = (T t₀).ι f :=
    fun f hf => Subtype.ext hf
  have hlinkU : ∀ t, ∃ θ : ℝ, θ < 1 ∧ ∀ c : κg,
      ‖(T t).Φ ((T t).ι (algebraMap κg K c)) - (T t).ι (algebraMap κg K c)‖ ≤ θ :=
    fun t => exists_lt_one_norm_aut_sub_le hgK hG (FF t)
  have hlink : ∀ t (c : κg), ‖(T t).Φ ((T t).ι (algebraMap κg K c)) - (T t).ι (algebraMap κg K c)‖ < 1 :=
    fun t c => by obtain ⟨θ, hθ, h⟩ := hlinkU t; exact (h c).trans_lt hθ
  haveI : Algebra.EssFiniteType κg K := essFiniteType_of_affine hgK hA
  haveI : CharP κg p := charP_of_injective_algebraMap (algebraMap k κg).injective p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p := charP_of_injective_algebraMap (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).injective p
  have hfg : (frobenius κg p).Finite := frobenius_finite_of_affine p hA
  have hfK : (frobenius K p).Finite := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType (p := p) κg K hfg
  obtain ⟨⟨D, t, ht⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) K hfK
  have hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q := fun Q hQ =>
    Desingularization.LogResolution.ThickLocalUniformization.countableNearbyFiberOfFinite p k κg K (Desingularization.AbsorbingWords.RealHahnSeries κ) hfg D t ht Q fun c => by
      rw [hQ, normAbsoluteValue_apply, hgK]; exact hn _ c.2
  have hroom' : Cardinal.lift.{u} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{u} (Cardinal.mk κ) := by
    simpa only [Cardinal.lift_id] using hroom
  obtain ⟨S, hs1, hs2, hs3, hs4, hs5, hNil⟩ := existsAttachedSystem k κg K κ p ι₀ hroom' (normAbsoluteValue K)
    (fun c => by rw [normAbsoluteValue_apply, hgK]; exact hn _ c.2) D t hfib (Fin n) N (fun _ => E) T hlink
  have hC : IsAttachedSystem T S := ⟨hs1, hs2, hs3, hs4, hs5⟩
  obtain ⟨eT, ⟨tay⟩⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_taylorDatum_of_frobenius_finite p κg hfg
  have hr : ∃ r : K, r ≠ 0 ∧ Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K r < 1 := by
    obtain ⟨x, hx, hx0, hx1⟩ := hValuedFunctionField.2
    refine ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h), ?_⟩
    change ‖x‖₊ < 1
    exact_mod_cast hx1
  have hact : ∀ b a' Q Q', Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → (T t₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then sd.ℓ else sd.ℓi).act Q ![a' j₀] :=
    fun b a' Q Q' hQ h => sd.act_eq _ _ _ _ (preservesValuation_of_mem_pointsOver hQ) (hTA t₀ h)
  have hHenselPresentation : ∀ t, (T t).HasHenselPresentationOver (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (algebraMap κg K).fieldRange := fun t => by
    rw [hrange]; exact hP k κ κg K hValuedFunctionField N a hG (FF t)
  have hX : ∀ (R : S.AdditiveFamily t₀ j₀) (M : ℕ) (sh : List (((Fin n × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∃ u h, ExtendsToOpenParameters S R sh u h ∧ HasPointLettersWithGround (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) T t₀ S M u h ω (groundComapSubfield κg K) := by
    intro R M sh hBal hgen
    have := hS k κg K κ p eT tay ι₀ hroom' (normAbsoluteValue K) (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (fun _ => rfl) hr
      (fun c => by rw [normAbsoluteValue_apply, hgK]; exact hn _ c.2) (Fin n) N D
      (fun _ => E) T S hC hlinkU hHenselPresentation t₀ j₀ R sd.ℓ sd.ℓi sd.gr (preservesResidueClass_of_isInversePointMap sd.gr sd.inv)
      (sd.grℓ.1.trans hrange.symm) (sd.grℓ.2.trans hrange.symm) hact M sh hBal hgen ω
      (fun t => hχT ω t (hωs t)) (hΦT ω hωf)
    rwa [hrange] at this
  exact exists_inverse_letter_pair_of_isAttachedSystem hCommutingAction hL hBig hsm hG FF hGrp t₀ j₀ sd ω hωT gK hγ hγ1 hroom T hTA hAT hχT hΦT hlink S hC hNil hX

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
