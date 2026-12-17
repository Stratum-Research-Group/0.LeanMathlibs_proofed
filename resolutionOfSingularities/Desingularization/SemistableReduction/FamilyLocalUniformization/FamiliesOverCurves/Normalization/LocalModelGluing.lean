import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.SemistableModelDefs
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

def FiniteClosedComplementOfDimLeOne : Prop :=
  ∀ (B : Scheme.{u}) [IsIntegral B] [IsNoetherian B], (∀ b : B, ringKrullDim (B.presheaf.stalk b) ≤ 1) →
    ∀ V : B.Opens, (V : Set B).Nonempty → {b : B | b ∉ V}.Finite ∧ ∀ b : B, b ∉ V → IsClosed ({b} : Set B)

def FlatFromSpecStalk : Prop := ∀ (B : Scheme.{u}) (t : B), Flat (B.fromSpecStalk t)

def StalkMapBijectiveOfFlatPreimmersion : Prop :=
  ∀ (P Y : Scheme.{u}) (φ : P ⟶ Y) [IsPreimmersion φ] [Flat φ] (x : P), Function.Bijective (φ.stalkMap x).hom

def IdealSheafComapAffineEqMap : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) (I : Y.IdealSheafData) (U : Y.affineOpens) (U' : X.affineOpens) (e : U'.1 ≤ f ⁻¹ᵁ U.1),
    (I.comap f).ideal U' = (I.ideal U).map (f.appLE U.1 U'.1 e).hom

def IsBlowupPullbackSndOfFlat : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u} → ∀ (Y W P : Scheme.{u}) (π : W ⟶ Y) (I : Y.IdealSheafData) (j : P ⟶ Y) [Flat j],
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I → Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (Limits.pullback.snd π j) (I.comap j)

def ExistsComapEqOfSupportInClosedFiber : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u} → ∀ (B Y : Scheme.{u}) (h : Y ⟶ B) [B.IsSeparated] (t : B), IsClosed ({t} : Set B) →
    ∀ a : (Limits.pullback h (B.fromSpecStalk t)).IdealSheafData,
      (∀ x ∈ a.support, Limits.pullback.snd h (B.fromSpecStalk t) x = IsLocalRing.closedPoint (B.presheaf.stalk t)) →
      ∃ a' : Y.IdealSheafData, a'.comap (Limits.pullback.fst h (B.fromSpecStalk t)) = a ∧ ∀ y ∈ a'.support, h y = t

def ExistsIdealSheafComapEqOverFinitePoints : Prop :=
  ∀ (B Y : Scheme.{u}) (h : Y ⟶ B) (T : Finset B) (a' : B → Y.IdealSheafData), (∀ t ∈ T, IsClosed ({t} : Set B)) →
    (∀ t ∈ T, ∀ y ∈ (a' t).support, h y = t) →
    ∃ a : Y.IdealSheafData, (∀ y ∈ a.support, h y ∈ T) ∧
      ∀ t ∈ T, a.comap (Limits.pullback.fst h (B.fromSpecStalk t)) = (a' t).comap (Limits.pullback.fst h (B.fromSpecStalk t))

def ExistsProperBlowupIsoOffSupport : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a : Y.IdealSheafData), ∃ (W : Scheme.{u}) (π : W ⟶ Y),
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ IsProper π ∧ ∀ U : Y.Opens, (∀ y ∈ a.support, y ∉ U) → IsIso (π ∣_ U)

def SemistableAtTransferOfStalkMapBijective : Prop :=
  ∀ (W₁ W₂ B₁ B₂ : Scheme.{u}) (φ : W₁ ⟶ W₂) (β : B₁ ⟶ B₂) (g₁ : W₁ ⟶ B₁) (g₂ : W₂ ⟶ B₂), φ ≫ g₂ = g₁ ≫ β →
    ∀ w : W₁, Function.Bijective (φ.stalkMap w).hom → Function.Bijective (β.stalkMap (g₁ w)).hom →
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableAt g₁ w → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableAt g₂ (φ w)

def IsRegularLocalRingOfQuotientByNonZeroDivisor : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (x : A), x ∈ IsLocalRing.maximalIdeal A → x ∈ nonZeroDivisors A →
    IsRegularLocalRing (A ⧸ Ideal.span {x}) →
    IsRegularLocalRing A ∧ ∃ (m : ℕ) (z : Fin (m + 1) → A), z 0 = x ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal A ∧
      ringKrullDim A = ((m + 1 : ℕ) : WithBot ℕ∞)

def IsRegularLocalRingFiberOfStandardSmooth : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsStandardSmooth R A] (P : Ideal A) [P.IsPrime],
    IsRegularLocalRing (Localization.AtPrime P ⧸ (P.comap (algebraMap R A)).map (algebraMap R (Localization.AtPrime P)))

def IsStrictSemistableOfSmoothOverRegularDimLeOne : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsFieldOrDvrOfRegularDimLeOne.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingOfQuotientByNonZeroDivisor.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth.{u} → ∀ (Y B : Scheme.{u}) (h : Y ⟶ B) [IsIntegral B] [IsLocallyNoetherian B] [Smooth h],
    (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) ≤ 1) → Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable h

def SemistableAtGeneralizationOfLocalBlowup : Prop :=
  ∀ (B Y W : Scheme.{u}) (h : Y ⟶ B) (π : W ⟶ Y) (a : Y.IdealSheafData) (t : B), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a →
    ∀ (at' : (Limits.pullback h (B.fromSpecStalk t)).IdealSheafData) (Wt : Scheme.{u}) (πt : Wt ⟶ Limits.pullback h (B.fromSpecStalk t)),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong πt at' → a.comap (Limits.pullback.fst h (B.fromSpecStalk t)) = at' →
      Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (πt ≫ Limits.pullback.snd h (B.fromSpecStalk t)) →
      ∀ w : W, (π ≫ h) w ⤳ t → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableAt (π ≫ h) w

def SemistableAtGeneralizationOfFlatBaseChange : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FlatFromSpecStalk.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.StalkMapBijectiveOfFlatPreimmersion.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtTransferOfStalkMapBijective.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtGeneralizationOfLocalBlowup.{u}

def SemistableOverSmoothLocus : Prop :=
  ∀ (B Y W : Scheme.{u}) (h : Y ⟶ B) (π : W ⟶ Y) [IsIntegral B] [IsLocallyNoetherian B] (V : B.Opens),
    (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) ≤ 1) →
    Smooth (h ∣_ V) → IsIso (π ∣_ (h ⁻¹ᵁ V)) → ∀ w : W, (π ≫ h) w ∈ V → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableAt (π ≫ h) w

def SemistableOverSmoothLocusOfSmoothSemistable : Prop :=
  (∀ (Y B : Scheme.{u}) (h : Y ⟶ B) [IsIntegral B] [IsLocallyNoetherian B] [Smooth h],
    (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) ≤ 1) → Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable h) →
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtTransferOfStalkMapBijective.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocus.{u}

theorem existsSemistableBlowupOfLocalModels_of_localBlowup (hFiniteClosedComplement : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteClosedComplementOfDimLeOne.{u}) (hCA : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u}) (hEx : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.{u}) (hInf : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.{u}) (hBl : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsProperBlowupIsoOffSupport.{u})
    (hLoc : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtGeneralizationOfLocalBlowup.{u}) (hOff : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocus.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsSemistableBlowupOfLocalModels.{u} := by
  intro B Y h _ _ _ _ _ hreg V hne hsm hloc
  classical
  obtain ⟨hfin, hcl⟩ := hFiniteClosedComplement B (fun b => (hreg b).2) V hne
  choose a_ W_ π_ h1 h2 h3 using hloc
  choose a' ha1 ha2 using fun t ht => hEx hCA B Y h t (hcl t ht) (a_ t ht) (h2 t ht)
  obtain ⟨a, hs, hc⟩ := hInf B Y h hfin.toFinset (fun t => if ht : t ∉ V then a' t ht else ⊤)
    (fun t ht => hcl t (by simpa using ht))
    (fun t ht y hy => by
      have ht' : t ∉ V := by simpa using ht
      simp only [dif_pos ht'] at hy
      exact ha2 t ht' y hy)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian h
  obtain ⟨W, π, hb, hp, hi⟩ := hBl Y a
  have hiso : IsIso (π ∣_ (h ⁻¹ᵁ V)) := hi _ fun y hy hyV => by
    have := hs y hy
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this hyV
  refine ⟨a, W, π, hb, hp, hiso, fun w => ?_⟩
  by_cases hw : (π ≫ h) w ∈ V
  · exact hOff B Y W h π V hreg hsm hiso w hw
  · refine hLoc B Y W h π a _ hb (a_ _ hw) (W_ _ hw) (π_ _ hw) (h1 _ hw) ?_ (h3 _ hw) w specializes_rfl
    rw [hc _ (by simpa using hw), dif_pos hw]
    exact ha1 _ hw

theorem existsSemistableBlowupOfLocalModels_of_flatBaseChange (hFiniteClosedComplement : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteClosedComplementOfDimLeOne.{u}) (hFS : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FlatFromSpecStalk.{u}) (hStalkMapBijective : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.StalkMapBijectiveOfFlatPreimmersion.{u}) (hCA : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IdealSheafComapAffineEqMap.{u}) (hFB : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsBlowupPullbackSndOfFlat.{u}) (hEx : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsComapEqOfSupportInClosedFiber.{u})
    (hInf : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsIdealSheafComapEqOverFinitePoints.{u}) (hBl : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsProperBlowupIsoOffSupport.{u}) (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtTransferOfStalkMapBijective.{u}) (hFieldOrDvr : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsFieldOrDvrOfRegularDimLeOne.{u}) (hRL : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingOfQuotientByNonZeroDivisor.{u}) (hRegularFiberStandardSmooth : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth.{u}) (hSm : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsStrictSemistableOfSmoothOverRegularDimLeOne.{u})
    (hLoc : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableAtGeneralizationOfFlatBaseChange.{u}) (hOff : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableOverSmoothLocusOfSmoothSemistable.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsSemistableBlowupOfLocalModels.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.existsSemistableBlowupOfLocalModels_of_localBlowup hFiniteClosedComplement hCA hEx hInf hBl (hLoc hFS hStalkMapBijective hCA hFB hT) (hOff (fun Y B h _ _ _ => hSm hFieldOrDvr hRL hRegularFiberStandardSmooth Y B h) hT)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
