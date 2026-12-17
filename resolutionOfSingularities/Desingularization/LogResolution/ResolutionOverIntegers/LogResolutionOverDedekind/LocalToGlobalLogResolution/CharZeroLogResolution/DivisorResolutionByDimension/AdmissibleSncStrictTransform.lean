import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceRebase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncOfNormalCrossingsPosition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.AdmissibleSequenceBundle
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.AdmissibleSequenceKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.SncBoundarySubfamily
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SncIdealFamilyPrimeFactors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOverMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace SncStrictTransformInduction

def IsAdmissibleEnd {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) (W : Scheme.{u}) (π : W ⟶ X) :
    Prop :=
  ∀ (ι : Type) (F : ι → X.IdealSheafData) (Ex : List X.IdealSheafData), (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F i)) →
    (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) →
    ∃ (M' : ι → W.IdealSheafData) (Ex' : List W.IdealSheafData), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial F Ex) (⟨W, π, M', Ex'⟩ : BlowupSequenceState X ι)

theorem isAdmissibleEnd_id {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) : IsAdmissibleEnd p Z X (𝟙 X) :=
  fun _ F Ex _ _ => ⟨F, Ex, Relation.ReflTransGen.refl⟩

theorem isAdmissibleEnd_of_isReachableByAdmissibleBlowups (hProj : AdmissibleSequenceReindex.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) {κ : Type}
    (M : κ → X.IdealSheafData) (t : BlowupSequenceState X κ) (ht : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M []) t) : IsAdmissibleEnd p Z t.W t.π := by
  intro ι F Ex hF hEx
  have hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim F (fun e : Fin Ex.length => Ex.get e) j) := by
    rintro (i | e)
    · exact hF i
    · exact hEx _ (List.get_mem _ _)
  obtain ⟨N', h1⟩ := admissibleSequenceCarriesDivisors_of_smooth admissibleSequenceSmooth existsPrincipalTransform k X p Z κ (ι ⊕ Fin Ex.length) M [] t ht _ hN
  have h2 := hProj k X p Z _ _ (Sum.inr : ι ⊕ Fin Ex.length → κ ⊕ (ι ⊕ Fin Ex.length)) _ _ _ h1
  have h3 := admissibleSequenceBundleExceptional k X p Z ι F Ex ⟨t.W, t.π, N', t.Ex⟩ h2
  exact ⟨_, _, h3⟩

theorem smooth_comp_of_isAdmissibleEnd {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) :
    Smooth (π ≫ p) ∧ LocallyOfFiniteType (π ≫ p) ∧ QuasiCompact (π ≫ p) := by
  obtain ⟨M', Ex', h⟩ := hA PEmpty (fun e => e.elim) [] (fun e => e.elim) (by simp)
  obtain ⟨h1, h2, h3, -⟩ := admissibleSequenceSmooth k X p Z _ _ _ _ h
  exact ⟨h1, h2, h3⟩

theorem krullDim_stalk_le_of_isAdmissibleEnd {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) (n : ℕ)
    (hn : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ (n : WithBot ℕ∞)) (w : W) :
    ringKrullDim (W.presheaf.stalk w) ≤ (n : WithBot ℕ∞) := by
  obtain ⟨M', Ex', h⟩ := hA PEmpty (fun e => e.elim) [] (fun e => e.elim) (by simp)
  exact admissibleSequenceKrullDimLe k X p Z _ _ _ _ h n hn w

theorem isAdmissibleEnd_comp {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) {Z' : Set W}
    (hZ : Z' ⊆ π.base ⁻¹' Z) {W' : Scheme.{u}} {π' : W' ⟶ W} (hA' : IsAdmissibleEnd (π ≫ p) Z' W' π') : IsAdmissibleEnd p Z W' (π' ≫ π) := by
  intro ι F Ex hF hEx
  obtain ⟨M₁, Ex₁, h1⟩ := hA ι F Ex hF hEx
  obtain ⟨c1, c2⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p Z ι F Ex _ h1 hF hEx
  obtain ⟨M₂, Ex₂, h2⟩ := hA' ι M₁ Ex₁ c1 c2
  exact ⟨M₂, Ex₂, h1.trans (admissibleSequenceRebase k X W p π Z Z' ι M₁ Ex₁ _ hZ h2)⟩

theorem support_strictTransformReduced {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    ((strictTransformReduced π Z P).support : Set W) = closure (π.base ⁻¹' ((P.support : Set X) \ Z)) := by
  rw [strictTransformReduced, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem strictTransformReduced_eq_top_of_support_subset {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) (h : (P.support : Set X) ⊆ Z) :
    strictTransformReduced π Z P = ⊤ := by
  have h0 : (⟨closure (π.base ⁻¹' ((P.support : Set X) \ Z)), isClosed_closure⟩ : TopologicalSpace.Closeds W) = ⊥ := by
    apply TopologicalSpace.Closeds.ext
    simp [Set.sdiff_eq_empty.2 h]
  rw [strictTransformReduced, h0, Scheme.IdealSheafData.vanishingIdeal_bot]

theorem support_strictTransformReduced_subset_preimage {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    ((strictTransformReduced π Z P).support : Set W) ⊆ π.base ⁻¹' (P.support : Set X) := by
  rw [support_strictTransformReduced]
  refine closure_minimal (fun w hw => hw.1) ?_
  exact P.support.isClosed.preimage π.continuous

theorem mul_le_right {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  show I.ideal U * J.ideal U ≤ I.ideal U
  exact Ideal.mul_le_left

theorem eq_top_of_isSncIdealFamily_of_eq {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} {H : ι → Ideal O} (h : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H) {i j : ι}
    (hij : i ≠ j) (he : H i = H j) : H i = ⊤ := by
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, _, _, c3⟩ := h
  have : IsRegularLocalRing O := hreg
  have hpr : ∀ k, Prime (z k) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.prime_of_isRegularParameterSystem z hz
  have hinj : ∀ k l, Associated (z k) (z l) → k = l := fun k l h => Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.eq_of_associated_of_isRegularParameterSystem z hz h
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.1 hP.symm
    have h1 : IsUnit (z k ^ b k) := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (hpr k).not_isUnit ((isUnit_pow_iff hk).1 h1)
  by_contra hne
  have hex : ∃ k, a i k ≠ 0 := by
    by_contra hc
    have hc' : ∀ k, a i k = 0 := fun k => by
      by_contra h0
      exact hc ⟨k, h0⟩
    exact hne (by rw [hH i]; simp [hc'])
  obtain ⟨k, hk⟩ := hex
  have h1 : z k ∣ ∏ l, z l ^ a i l := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.prime_dvd_prod_pow_iff z hpr hinj (a i) k).2 hk
  have h2 : (∏ l, z l ^ a i l) ∣ ∏ l, z l ^ a j l := by
    have : Ideal.span {∏ l, z l ^ a j l} ≤ Ideal.span {∏ l, z l ^ a i l} := by rw [← hH i, ← hH j, he]
    exact Ideal.span_singleton_le_span_singleton.1 this
  have h3 := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.prime_dvd_prod_pow_iff z hpr hinj (a j) k).1 (h1.trans h2)
  exact hij (c3 i j k (hb k) hk h3)

theorem notMem_support_of_isSimpleNormalCrossingsBoundaryAt_of_eq {X : Scheme.{u}} {κ : Type} (N : κ → X.IdealSheafData) {x : X} (h : IsSimpleNormalCrossingsBoundaryAt N [] x) {i j : κ} (hij : i ≠ j)
    (he : N i = N j) : x ∉ (N i).support := by
  intro hx
  have h0 := h
  unfold IsSimpleNormalCrossingsBoundaryAt Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncAt at h0
  rw [PrincipalizationInvariant.stalkIdeal_top] at h0
  refine (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X (N i) x).1 hx
    (eq_top_of_isSncIdealFamily_of_eq h0 (i := Sum.inl i) (j := Sum.inl j) (fun e => hij (Sum.inl.inj e)) ?_)
  show stalkIdeal (N i) x = stalkIdeal (N j) x
  rw [he]

theorem isSimpleNormalCrossingsBoundaryAt_of_injective_of_le {X : Scheme.{u}} {ι κ : Type} {M : ι → X.IdealSheafData} {Ex : List X.IdealSheafData}
    {N : κ → X.IdealSheafData} (g : κ → ι) (hg : Function.Injective g) (hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N j))
    (hle : ∀ j, M (g j) ≤ N j) {x : X} (h : IsSimpleNormalCrossingsBoundaryAt M Ex x) : IsSimpleNormalCrossingsBoundaryAt N [] x :=
  sncBoundaryOfDivisorsOfMembers X ι κ M Ex N (fun j => Sum.inl (g j)) (fun _ _ e => hg (Sum.inl.inj e)) hN hle x h

theorem isSimpleNormalCrossingsBoundaryAt_of_stalkIdeal_eq_top_off_range {X : Scheme.{u}} {κ κ' : Type} (N : κ → X.IdealSheafData) (g : κ' → κ) (x : X)
    (htop : ∀ j, (∀ j', g j' ≠ j) → stalkIdeal (N j) x = ⊤) (h : IsSimpleNormalCrossingsBoundaryAt (fun j' => N (g j')) [] x) : IsSimpleNormalCrossingsBoundaryAt N [] x := by
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := κ' ⊕ Fin ([] : List X.IdealSheafData).length)
    (fun j => match j with
      | Sum.inl j => if hj : ∃ j', g j' = j then some (Sum.inl hj.choose) else none
      | Sum.inr _ => none) ?_ ?_ ?_ h
  · rintro (j | e) (j' | e') c h1 h2
    · by_cases t1 : ∃ a, g a = j
      · by_cases t2 : ∃ a, g a = j'
        · simp only [t1, t2, dif_pos, Option.some.injEq] at h1 h2
          have h3 : t1.choose = t2.choose := Sum.inl.inj (h1.trans h2.symm)
          rw [← t1.choose_spec, ← t2.choose_spec, h3]
        · simp [t2] at h2
      · simp [t1] at h1
    · exact absurd e'.2 (by simp)
    · exact absurd e.2 (by simp)
    · exact absurd e.2 (by simp)
  · rintro (j | e) h1
    · by_cases t1 : ∃ a, g a = j
      · simp [t1] at h1
      · exact htop j (fun a ha => t1 ⟨a, ha⟩)
    · exact absurd e.2 (by simp)
  · rintro (j | e) c h1
    · by_cases t1 : ∃ a, g a = j
      · simp only [t1, dif_pos, Option.some.injEq] at h1
        subst h1
        show stalkIdeal (N j) x = stalkIdeal (N (g t1.choose)) x
        rw [t1.choose_spec]
      · simp [t1] at h1
    · exact absurd e.2 (by simp)

theorem isSimpleNormalCrossingsBoundaryAt_of_isEmpty {X : Scheme.{u}} {κ : Type} [IsEmpty κ] (N : κ → X.IdealSheafData) (x : X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) : IsSimpleNormalCrossingsBoundaryAt N [] x := by
  obtain ⟨n, z, hz⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MaximalIrreducibleSubsets.exists_isRegularParameterSystem (X.presheaf.stalk x)
  show Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily _ (stalkIdeal ⊤ x) _
  rw [PrincipalizationInvariant.stalkIdeal_top]
  refine CoordinateSncFamily.isSncIdealFamily_of_isRegularParameterSystem hreg z hz _ (fun _ => none) ?_ (fun j k h => by simp at h) (fun j j' k h => by simp at h)
  rintro (j | e) _
  · exact isEmptyElim j
  · exact absurd e.2 (by simp)

theorem isSimpleNormalCrossingsBoundaryAt_sumElim_iff {X : Scheme.{u}} {κ : Type} (N : κ → X.IdealSheafData) (hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N j)) (j0 : κ)
    (x : X) : IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => N j0) (fun j : {j // j ≠ j0} => N j)) [] x ↔ IsSimpleNormalCrossingsBoundaryAt N [] x := by
  constructor
  · intro h
    refine isSimpleNormalCrossingsBoundaryAt_of_injective_of_le (fun j => if h : j = j0 then Sum.inl () else Sum.inr ⟨j, h⟩) ?_ hN ?_ h
    · intro a b e
      by_cases ha : a = j0
      · by_cases hb : b = j0
        · rw [ha, hb]
        · simp [ha, hb] at e
      · by_cases hb : b = j0
        · simp [ha, hb] at e
        · simpa [ha, hb] using e
    · intro j
      by_cases hj : j = j0
      · simp [hj]
      · simp [hj]
  · intro h
    refine isSimpleNormalCrossingsBoundaryAt_of_injective_of_le (Sum.elim (fun _ => j0) (fun j => j.1)) ?_ ?_ ?_ h
    · rintro (a | a) (b | b) e
      · rfl
      · exact absurd e.symm b.2
      · exact absurd e a.2
      · exact congrArg Sum.inr (Subtype.ext e)
    · rintro (a | a)
      · exact hN _
      · exact hN _
    · rintro (a | a)
      · exact le_rfl
      · exact le_rfl

theorem isLocallyGeneratedByNonZeroDivisor_strictTransformReduced_and_le (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} (hZ : IsClosed Z)
    {κ : Type} (N : κ → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X κ) (hr : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial N Ex) t) (j : κ)
    (hj : ¬ ((N j).support : Set X) ⊆ Z → IsReducedPrimeDivisor (N j)) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (strictTransformReduced t.π Z (N j)) ∧ t.M j ≤ strictTransformReduced t.π Z (N j) := by
  by_cases h : ((N j).support : Set X) ⊆ Z
  · rw [strictTransformReduced_eq_top_of_support_subset _ _ _ h]
    exact ⟨Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top _, le_top⟩
  · obtain ⟨h1, -, G, -, -, h2⟩ := hPr k X p Z hZ κ N Ex t hr j (hj h) h
    refine ⟨h1.1, ?_⟩
    rw [h2]
    exact mul_le_right _ _

theorem isReducedPrimeDivisor_strictTransformReduced (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} (hZ : IsClosed Z)
    {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) (P : X.IdealSheafData) (hP : IsReducedPrimeDivisor P)
    (hPZ : ¬ (P.support : Set X) ⊆ Z) :
    IsReducedPrimeDivisor (strictTransformReduced π Z P) ∧ ¬ ((strictTransformReduced π Z P).support : Set W) ⊆ π.base ⁻¹' Z := by
  obtain ⟨M', Ex', hr⟩ := hA Unit (fun _ => P) [] (fun _ => hP.1) (by simp)
  obtain ⟨h1, h2, -⟩ := hPr k X p Z hZ Unit (fun _ => P) [] _ hr () hP hPZ
  exact ⟨h1, h2⟩

theorem isSimpleNormalCrossingsBoundaryAt_strictTransformReduced_of_notMem (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] {Z : Set X} (hZ : IsClosed Z)
    {W : Scheme.{u}} {π : W ⟶ X} (hA : IsAdmissibleEnd p Z W π) {κ : Type} (N : κ → X.IdealSheafData)
    (hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N j)) (hN' : ∀ j, ¬ ((N j).support : Set X) ⊆ Z → IsReducedPrimeDivisor (N j)) (w : W)
    (hw : π.base w ∉ Z) (h : IsSimpleNormalCrossingsBoundaryAt N [] (π.base w)) : IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced π Z (N j)) [] w := by
  obtain ⟨M', Ex', hr⟩ := hA κ N [] hN (by simp)
  have h1 : IsSimpleNormalCrossingsBoundaryAt M' Ex' w := (admissibleSequenceIsoOffCenter k X p Z κ N [] _ hr w hw).1.2 h
  exact isSimpleNormalCrossingsBoundaryAt_of_injective_of_le id Function.injective_id (fun j => (isLocallyGeneratedByNonZeroDivisor_strictTransformReduced_and_le hPr p hZ N [] _ hr j (hN' j)).1)
    (fun j => (isLocallyGeneratedByNonZeroDivisor_strictTransformReduced_and_le hPr p hZ N [] _ hr j (hN' j)).2) h1

theorem strictTransformReduced_comp (hStrictTransformComp : StrictTransformComp.{u}) {k : Type u} [Field k] {X W : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (π : W ⟶ X) {Z : Set X} {Z' : Set W} (hZc : IsClosed Z') (hZ : Z' ⊆ π.base ⁻¹' Z) {W' : Scheme.{u}} {π' : W' ⟶ W}
    (hA' : IsAdmissibleEnd (π ≫ p) Z' W' π') (P : X.IdealSheafData) : strictTransformReduced (π' ≫ π) Z P = strictTransformReduced π' Z' (strictTransformReduced π Z P) := by
  obtain ⟨M', Ex', hr⟩ := hA' PEmpty (fun e => e.elim) [] (fun e => e.elim) (by simp)
  exact hStrictTransformComp k X W p π Z Z' hZc hZ PEmpty _ [] _ hr P

theorem isClosed_nonSimpleNormalCrossingsLocus {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {κ : Type} [Finite κ] (N : κ → X.IdealSheafData)
    (hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N j)) : IsClosed (nonSimpleNormalCrossingsLocus N []) := by
  have h := isOpenSncBoundaryLocus k X p κ N [] hN (by simp)
  rw [← isOpen_compl_iff]
  have he : (nonSimpleNormalCrossingsLocus N [])ᶜ = {x | IsSimpleNormalCrossingsBoundaryAt N [] x} := by
    ext x
    simp [nonSimpleNormalCrossingsLocus]
  rw [he]
  exact h

def ExistsAdmissibleSncStrictTransformOfCardLe (d n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p], (∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) →
    ∀ (κ : Type) [Finite κ], Nat.card κ ≤ n → ∀ Q : κ → X.IdealSheafData, (∀ j, IsReducedPrimeDivisor (Q j)) → Function.Injective Q →
    ∃ (W : Scheme.{u}) (π : W ⟶ X), IsAdmissibleEnd p (nonSimpleNormalCrossingsLocus Q []) W π ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced π (nonSimpleNormalCrossingsLocus Q []) (Q j)) [] w

theorem exists_isAdmissibleEnd_of_isEmpty {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] {κ : Type} [IsEmpty κ]
    (Q : κ → X.IdealSheafData) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X), IsAdmissibleEnd p (nonSimpleNormalCrossingsLocus Q []) W π ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced π (nonSimpleNormalCrossingsLocus Q []) (Q j)) [] w :=
  ⟨X, 𝟙 X, isAdmissibleEnd_id p _, fun w => isSimpleNormalCrossingsBoundaryAt_of_isEmpty _ w (Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth p w)⟩

theorem existsAdmissibleSncStrictTransformOfCardLe_zero (d : ℕ) : ExistsAdmissibleSncStrictTransformOfCardLe.{u} d 0 := by
  intro k _ _ X p _ _ _ _ κ _ hcard Q _ _
  have : IsEmpty κ := (Finite.card_eq_zero_iff).1 (Nat.le_zero.1 hcard)
  exact exists_isAdmissibleEnd_of_isEmpty p Q

theorem existsAdmissibleSncStrictTransformOfCardLe_succ (d : ℕ) (h1 : PrimeDivisorSncAlongStrictTransform.{u} d) (hStrictTransformComp : StrictTransformComp.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hProj : AdmissibleSequenceReindex.{u}) (n : ℕ)
    (IH : ExistsAdmissibleSncStrictTransformOfCardLe.{u} d n) : ExistsAdmissibleSncStrictTransformOfCardLe.{u} d (n + 1) := by
  intro k _ _ X p _ _ _ hdim κ _ hcard Q hQ hinj
  rcases isEmpty_or_nonempty κ with he | ⟨⟨j0⟩⟩
  · exact exists_isAdmissibleEnd_of_isEmpty p Q
  have hZc0 : IsClosed (nonSimpleNormalCrossingsLocus Q []) := isClosed_nonSimpleNormalCrossingsLocus p Q (fun j => (hQ j).1)
  have hZ1 : nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => Q j0) (fun j : {j // j ≠ j0} => Q j)) [] = nonSimpleNormalCrossingsLocus Q [] := by
    ext x
    show ¬ _ ↔ ¬ _
    rw [not_iff_not]
    exact isSimpleNormalCrossingsBoundaryAt_sumElim_iff Q (fun j => (hQ j).1) j0 x
  obtain ⟨t1, hr1, hs1⟩ := h1 k X p hdim (Q j0) {j // j ≠ j0} (fun j => Q j) (hQ j0) (fun j => hQ j)
    (fun a b e => Subtype.ext (hinj e)) (fun j e => j.2 (hinj e)) PEmpty (fun e => e.elim) [] (fun e => e.elim) (by simp)
  rw [hZ1] at hr1 hs1
  have hZmem : ∀ x, x ∉ nonSimpleNormalCrossingsLocus Q [] → IsSimpleNormalCrossingsBoundaryAt Q [] x := fun x hx => not_not.1 hx
  obtain ⟨Z, hZ⟩ : ∃ Z : Set X, Z = nonSimpleNormalCrossingsLocus Q [] := ⟨_, rfl⟩
  rw [← hZ] at hr1 hs1 hZmem hZc0 ⊢
  have hA1 : IsAdmissibleEnd p Z t1.W t1.π := isAdmissibleEnd_of_isReachableByAdmissibleBlowups hProj p Z _ t1 hr1
  obtain ⟨W1, π1, M1, E1⟩ := t1
  change IsAdmissibleEnd p Z W1 π1 at hA1
  change ∀ w ∈ ((strictTransformReduced π1 Z (Q j0)).support : Set W1), IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => strictTransformReduced π1 Z (Q j0))
    (fun j : {j // j ≠ j0} => strictTransformReduced π1 Z (Q j))) [] w at hs1
  obtain ⟨i1, i2, i3⟩ := smooth_comp_of_isAdmissibleEnd p hA1
  have hdim1 := krullDim_stalk_le_of_isAdmissibleEnd p hA1 (d + 1) hdim
  have hSp : ∀ j, ¬ ((Q j).support : Set X) ⊆ Z →
      IsReducedPrimeDivisor (strictTransformReduced π1 Z (Q j)) ∧ ¬ ((strictTransformReduced π1 Z (Q j)).support : Set W1) ⊆ π1.base ⁻¹' Z :=
    fun j hj => isReducedPrimeDivisor_strictTransformReduced hPr p hZc0 hA1 (Q j) (hQ j) hj
  have hSc : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (strictTransformReduced π1 Z (Q j)) := by
    intro j
    by_cases hj : ((Q j).support : Set X) ⊆ Z
    · rw [strictTransformReduced_eq_top_of_support_subset _ _ _ hj]
      exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top _
    · exact (hSp j hj).1.1
  have hoff1 : ∀ w, π1.base w ∉ Z → IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced π1 Z (Q j)) [] w := fun w hw =>
    isSimpleNormalCrossingsBoundaryAt_strictTransformReduced_of_notMem hPr p hZc0 hA1 Q (fun j => (hQ j).1) (fun j _ => hQ j) w hw (hZmem _ hw)
  have hcard2 : Nat.card {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} ≤ n :=
    Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finite.card_subtype_lt (x := j0) (by simp)) hcard)
  have hinj2 : Function.Injective
      (fun j : {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} => strictTransformReduced π1 Z (Q j)) := by
    intro a b e
    by_contra hne
    have hab : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    obtain ⟨w, hw, hwZ⟩ := Set.not_subset.1 (hSp a a.2.2).2
    exact notMem_support_of_isSimpleNormalCrossingsBoundaryAt_of_eq (fun j => strictTransformReduced π1 Z (Q j)) (hoff1 w hwZ) hab e hw
  obtain ⟨W2, π2, hA2, hs2⟩ := IH k W1 (π1 ≫ p) hdim1 {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} hcard2
    (fun j => strictTransformReduced π1 Z (Q j)) (fun j => (hSp j j.2.2).1) hinj2
  have hZ2c : IsClosed (nonSimpleNormalCrossingsLocus (fun j : {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} => strictTransformReduced π1 Z (Q j)) []) :=
    isClosed_nonSimpleNormalCrossingsLocus (π1 ≫ p) _ (fun j => hSc j)
  have hZ2mem : ∀ w, IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced π1 Z (Q j)) [] w →
      w ∉ nonSimpleNormalCrossingsLocus (fun j : {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} => strictTransformReduced π1 Z (Q j)) [] := fun w hw hn =>
    hn (isSimpleNormalCrossingsBoundaryAt_of_injective_of_le (fun j : {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} => j.1) Subtype.val_injective
      (fun j => hSc j) (fun j => le_rfl) hw)
  obtain ⟨Z2, hZ2⟩ : ∃ Z2 : Set W1,
      Z2 = nonSimpleNormalCrossingsLocus (fun j : {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} => strictTransformReduced π1 Z (Q j)) [] := ⟨_, rfl⟩
  rw [← hZ2] at hA2 hs2 hZ2c hZ2mem
  have hZ2sub : Z2 ⊆ π1.base ⁻¹' Z := by
    intro w hw
    by_contra hwZ
    exact hZ2mem w (hoff1 w hwZ) hw
  refine ⟨W2, π2 ≫ π1, isAdmissibleEnd_comp p hA1 hZ2sub hA2, fun w => ?_⟩
  have hcomp : ∀ j, strictTransformReduced (π2 ≫ π1) Z (Q j) = strictTransformReduced π2 Z2 (strictTransformReduced π1 Z (Q j)) :=
    fun j => strictTransformReduced_comp hStrictTransformComp p π1 hZ2c hZ2sub hA2 (Q j)
  simp only [hcomp]
  by_cases hw : w ∈ (strictTransformReduced π2 Z2 (strictTransformReduced π1 Z (Q j0))).support
  · have hw1 : π2.base w ∈ (strictTransformReduced π1 Z (Q j0)).support := support_strictTransformReduced_subset_preimage _ _ _ hw
    have hb2 : IsSimpleNormalCrossingsBoundaryAt (fun j => strictTransformReduced π1 Z (Q j)) [] (π2.base w) :=
      (isSimpleNormalCrossingsBoundaryAt_sumElim_iff (fun j => strictTransformReduced π1 Z (Q j)) hSc j0 _).1 (hs1 _ hw1)
    refine isSimpleNormalCrossingsBoundaryAt_strictTransformReduced_of_notMem hPr (π1 ≫ p) hZ2c hA2 (fun j => strictTransformReduced π1 Z (Q j)) hSc ?_ w (hZ2mem _ hb2) hb2
    intro j hj
    by_cases hjZ : ((Q j).support : Set X) ⊆ Z
    · exact absurd (by rw [strictTransformReduced_eq_top_of_support_subset _ _ _ hjZ]; simp) hj
    · exact (hSp j hjZ).1
  · refine isSimpleNormalCrossingsBoundaryAt_of_stalkIdeal_eq_top_off_range _ (fun j : {j : κ // j ≠ j0 ∧ ¬ ((Q j).support : Set X) ⊆ Z} => j.1) w ?_ (hs2 w)
    intro j hj
    by_cases hj0 : j = j0
    · rw [hj0]
      by_contra hn
      exact hw ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop _ _ _).2 hn)
    · have hjZ : ((Q j).support : Set X) ⊆ Z := by
        by_contra hc
        exact hj ⟨j, hj0, hc⟩ rfl
      rw [strictTransformReduced_eq_top_of_support_subset π1 Z _ hjZ, strictTransformReduced_eq_top_of_support_subset π2 Z2 ⊤ (by simp), PrincipalizationInvariant.stalkIdeal_top]

theorem forall_existsAdmissibleSncStrictTransformOfCardLe (d : ℕ) (h1 : PrimeDivisorSncAlongStrictTransform.{u} d) (hStrictTransformComp : StrictTransformComp.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hProj : AdmissibleSequenceReindex.{u}) :
    ∀ n, ExistsAdmissibleSncStrictTransformOfCardLe.{u} d n
  | 0 => existsAdmissibleSncStrictTransformOfCardLe_zero d
  | n + 1 => existsAdmissibleSncStrictTransformOfCardLe_succ d h1 hStrictTransformComp hPr hProj n (forall_existsAdmissibleSncStrictTransformOfCardLe d h1 hStrictTransformComp hPr hProj n)

end SncStrictTransformInduction

theorem primeDivisorsSncInDimSucc_of_primeDivisorSncAlongStrictTransform (d : ℕ) (h1 : PrimeDivisorSncAlongStrictTransform.{u} d) (hStrictTransformComp : StrictTransformComp.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hProj : AdmissibleSequenceReindex.{u}) :
    PrimeDivisorsSncInDimSucc.{u} d := by
  intro k _ _ X p _ _ _ hdim N Q hQ hinj ι F Ex hF hEx
  obtain ⟨W, π, hA, hs⟩ := SncStrictTransformInduction.forall_existsAdmissibleSncStrictTransformOfCardLe d h1 hStrictTransformComp hPr hProj N k X p hdim (Fin N) (by simp) Q hQ hinj
  obtain ⟨M', Ex', hr⟩ := hA ι F Ex hF hEx
  exact ⟨⟨W, π, M', Ex'⟩, hr, hs⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
