import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceRebase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.BoundarySupportTransform
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace ReachableSncBoundary

theorem isReachableByAdmissibleBlowups_mono {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {Z Z' : Set X} (h : Z ⊆ Z') {ι : Type}
    {s t : BlowupSequenceState X ι} (hr : IsReachableByAdmissibleBlowups p Z s t) : IsReachableByAdmissibleBlowups p Z' s t := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    obtain ⟨C, f, h1, h2, h3, h4⟩ := hab
    exact ih.tail ⟨C, f, h1, h2, h3.trans (Set.preimage_mono h), h4⟩

theorem support_memberTransforms_subset_preimage {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z S : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) (i : ι) (hs : ((s.M i).support : Set s.W) ⊆ s.π.base ⁻¹' S) (h : IsReachableByAdmissibleBlowups p Z s t) :
    ((t.M i).support : Set t.W) ⊆ t.π.base ⁻¹' S := by
  induction h with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨C, f, -, -, -, hπ, hM, -⟩ := hbc
    intro x hx
    have h1 : b.π.base (f.base x) ∈ S := ih (BoundarySupportPreimage.map_mem_support_of_isPrincipalTransform (hM i) hx)
    rw [hπ]
    simpa using h1

theorem exceptionalIdeals_support_subset_preimage {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) (hs : ∀ D ∈ s.Ex, (D.support : Set s.W) ⊆ s.π.base ⁻¹' Z) (h : IsReachableByAdmissibleBlowups p Z s t) :
    ∀ D ∈ t.Ex, (D.support : Set t.W) ⊆ t.π.base ⁻¹' Z := by
  induction h with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨C, f, -, -, hC, hπ, -, Ex', hE, hEx⟩ := hbc
    intro D hD x hx
    rw [hEx, List.mem_append, List.mem_singleton] at hD
    have key : b.π.base (f.base x) ∈ Z := by
      rcases hD with hD | rfl
      · obtain ⟨D₀, hD₀, hR⟩ := BoundarySupportPreimage.exists_related_of_mem_right hE D hD
        exact ih D₀ hD₀ (BoundarySupportPreimage.map_mem_support_of_isPrincipalTransform hR hx)
      · exact hC ((BoundarySupportPreimage.mem_support_comap_iff f C x).mp hx)
    rw [hπ]
    simpa using key

theorem memberTransforms_eq_top_of_eq_top {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) (i : ι) (hs : s.M i = ⊤) (h : IsReachableByAdmissibleBlowups p Z s t) : t.M i = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  have h1 := support_memberTransforms_subset_preimage p Z ∅ s t i (by rw [hs]; simp) h
  apply TopologicalSpace.Closeds.ext
  exact Set.eq_empty_of_subset_empty (by simpa using h1)

theorem support_strictTransformReduced {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    ((strictTransformReduced π Z P).support : Set W) = closure (π.base ⁻¹' ((P.support : Set X) \ Z)) := by
  rw [strictTransformReduced, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem support_strictTransformReduced_subset {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    ((strictTransformReduced π Z P).support : Set W) ⊆ π.base ⁻¹' (P.support : Set X) := by
  rw [support_strictTransformReduced]
  exact closure_minimal (Set.preimage_mono Set.sdiff_subset) (P.support.isClosed.preimage π.continuous)

theorem supportUnion_subset {X : Scheme.{u}} {Ex : List X.IdealSheafData} {S : Set X} (h : ∀ D ∈ Ex, (D.support : Set X) ⊆ S) :
    supportUnion Ex ⊆ S :=
  Set.iUnion_subset fun _ => h _ (List.get_mem _ _)

theorem support_mul_subset {X : Scheme.{u}} {A B : X.IdealSheafData} {S : Set X} (hA : (A.support : Set X) ⊆ S)
    (hB : (B.support : Set X) ⊆ S) : ((A * B).support : Set X) ⊆ S := by
  rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
  exact Set.union_subset hA hB

theorem isReducedPrimeDivisor_strictTransformReduced_of_isReachable (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (hZ : IsClosed Z) {ι : Type} (M : ι → X.IdealSheafData)
    (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι) (ht : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) (P : X.IdealSheafData) (hP : IsReducedPrimeDivisor P)
    (hout : ¬ (P.support : Set X) ⊆ Z) :
    IsReducedPrimeDivisor (strictTransformReduced t.π Z P) ∧ ¬ ((strictTransformReduced t.π Z P).support : Set t.W) ⊆ t.π.base ⁻¹' Z := by
  obtain ⟨N', hN'⟩ := admissibleSequenceCarriesDivisors_of_smooth admissibleSequenceSmooth existsPrincipalTransform k X p Z ι Unit M Ex t ht (fun _ => P) (fun _ => hP.1)
  have h := hPr k X p Z hZ (ι ⊕ Unit) _ Ex _ hN' (Sum.inr ()) hP hout
  exact ⟨h.1, h.2.1⟩

theorem exists_memberTransforms_eq_prod_strictTransformReduced_mul (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hMul : AdmissibleSequenceTransformMul.{u}) {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (hZ : IsClosed Z) {J : Type}
    (M : J → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X J) (ht : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t)
    (hM : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) {N : ℕ} (P : Fin N → X.IdealSheafData) (hP : ∀ j, IsReducedPrimeDivisor (P j))
    (hout : ∀ j, ¬ ((P j).support : Set X) ⊆ Z) (a : Fin N → J) (b : Finset (Fin N) → J) (ha : ∀ j, M (a j) = P j)
    (hb : ∀ S, M (b S) = ∏ j ∈ S, P j) (S : Finset (Fin N)) :
    ∃ G : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t.W) ⊆ supportUnion t.Ex ∧
      t.M (b S) = (∏ j ∈ S, strictTransformReduced t.π Z (P j)) * G := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : t.M (b ∅) = ⊤ := memberTransforms_eq_top_of_eq_top p Z (BlowupSequenceState.initial M Ex) t (b ∅) (by
      show M (b ∅) = ⊤
      rw [hb, Finset.prod_empty]; rfl) ht
    refine ⟨⊤, Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_top, by simp, ?_⟩
    rw [h0, Finset.prod_empty, one_mul]
  | insert c S hc ih =>
    obtain ⟨G₂, hG₂, hs₂, he₂⟩ := ih
    obtain ⟨G₃, hG₃, hs₃, he₃⟩ := hMul k X p Z J M Ex t ht hM (b (insert c S)) (a c) (b S) (by
      rw [hb, ha, hb, Finset.prod_insert hc])
    obtain ⟨-, -, G₁, hG₁, hs₁, he₁⟩ := hPr k X p Z hZ J M Ex t ht (a c) (by rw [ha]; exact hP c) (by rw [ha]; exact hout c)
    rw [ha] at he₁
    refine ⟨G₁ * G₂ * G₃, Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul hG₁ hG₂) hG₃,
      support_mul_subset (support_mul_subset hs₁ hs₂) hs₃, ?_⟩
    rw [he₃, he₁, he₂, Finset.prod_insert hc, mul_mul_mul_comm, mul_assoc]

theorem exists_isReachable_isSimpleNormalCrossingsBoundaryAt (hC : PrincipalizeInnerDivisor.{u}) (hE : SeparatePrimesOfSameMember.{u}) (hD : RemoveExceptionalExcess.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X)
    (hZ : IsClosed Z) (N : ℕ) (P : Fin N → X.IdealSheafData) (ι : Type) [Finite ι] (σ : Fin N → ι) (M R : ι → X.IdealSheafData)
    (Ex : List X.IdealSheafData) (hP : ∀ j, IsReducedPrimeDivisor (P j)) (hout : ∀ j, ¬ ((P j).support : Set X) ⊆ Z)
    (hsnc : ∀ w, IsSimpleNormalCrossingsBoundaryAt P [] w) (hR : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (R i)) (hRZ : ∀ i, ((R i).support : Set X) ⊆ Z)
    (hEc : ∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) (hEZ : ∀ D ∈ Ex, (D.support : Set X) ⊆ Z)
    (hM : ∀ i, M i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * R i)
    (hint : ∀ a b, a ≠ b → σ a = σ b → ((P a).support : Set X) ∩ (P b).support ⊆ Z) :
    ∃ t : BlowupSequenceState X ι, IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t ∧ ∀ w, IsSimpleNormalCrossingsBoundaryAt t.M t.Ex w := by
  obtain ⟨t2, X', h2, hs2, hEc2, hEZ2, hXc2, hXs2, hM2⟩ := hC k X p Z hZ N P ι σ M R Ex hP hout hsnc hR hRZ hEc hEZ hM
  obtain ⟨i1, i2, i3, -⟩ := admissibleSequenceSmooth k X p Z ι M Ex t2 h2
  have hZ2 : IsClosed (t2.π.base ⁻¹' Z) := hZ.preimage t2.π.continuous
  have hP2 := fun j => isReducedPrimeDivisor_strictTransformReduced_of_isReachable hPr p Z hZ M Ex t2 h2 (P j) (hP j) (hout j)
  obtain ⟨t3, X'', h3, hs3, hEc3, hEZ3, hXc3, hXs3, hM3, hdis⟩ := hE k t2.W (t2.π ≫ p) (t2.π.base ⁻¹' Z) hZ2 N
    (fun j => strictTransformReduced t2.π Z (P j)) ι σ t2.M X' t2.Ex (fun j => (hP2 j).1) (fun j => (hP2 j).2) hs2 hEc2 hEZ2 hXc2 hXs2 hM2
    (fun a b hab hσ x hx => hint a b hab hσ ⟨support_strictTransformReduced_subset t2.π Z (P a) hx.1, support_strictTransformReduced_subset t2.π Z (P b) hx.2⟩)
  obtain ⟨j1, j2, j3, -⟩ := admissibleSequenceSmooth k t2.W (t2.π ≫ p) (t2.π.base ⁻¹' Z) ι t2.M t2.Ex t3 h3
  have hP3 := fun j => isReducedPrimeDivisor_strictTransformReduced_of_isReachable hPr (t2.π ≫ p) (t2.π.base ⁻¹' Z) hZ2 t2.M t2.Ex t3 h3 _ (hP2 j).1 (hP2 j).2
  obtain ⟨t4, h4, hs4⟩ := hD k t3.W (t3.π ≫ t2.π ≫ p) (t3.π.base ⁻¹' (t2.π.base ⁻¹' Z)) N
    (fun j => strictTransformReduced t3.π (t2.π.base ⁻¹' Z) (strictTransformReduced t2.π Z (P j))) ι σ t3.M X'' t3.Ex (fun j => (hP3 j).1) hs3 hEc3 hEZ3 hXc3 hXs3
    hM3 hdis
  have r4 := admissibleSequenceRebase k t2.W t3.W (t2.π ≫ p) t3.π (t2.π.base ⁻¹' Z) (t3.π.base ⁻¹' (t2.π.base ⁻¹' Z)) ι t3.M t3.Ex t4
    subset_rfl h4
  have r34 := Relation.ReflTransGen.trans h3 r4
  have r3 := admissibleSequenceRebase k X t2.W p t2.π Z (t2.π.base ⁻¹' Z) ι t2.M t2.Ex _ subset_rfl r34
  exact ⟨_, Relation.ReflTransGen.trans h2 r3, hs4⟩

end ReachableSncBoundary

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.ReachableSncBoundary in
theorem sncResolutionOfDivisorsInDimSucc_of_primeDivisorsSnc (hB1 : ∀ d, SncResolutionOfDivisorsInDimLe.{u} d → PrimeDivisorSncAlongStrictTransform.{u} d) (hBL : ∀ d, PrimeDivisorSncAlongStrictTransform.{u} d → PrimeDivisorsSncInDimSucc.{u} d)
    (hO : OuterInnerDecomposition.{u}) (hF : OuterDecompositionSnc.{u}) (hC : PrincipalizeInnerDivisor.{u}) (hE : SeparatePrimesOfSameMember.{u}) (hD : RemoveExceptionalExcess.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u})
    (hMul : AdmissibleSequenceTransformMul.{u}) (hStrictTransformComp : StrictTransformComp.{u}) (hProj : AdmissibleSequenceReindex.{u}) (hDim : AdmissibleSequenceKrullDimLe.{u}) : SncResolutionOfDivisorsInDimSucc.{u} := by
  intro d hT k _ _ X p _ _ _ hdim ι _ B hB
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨N, P, σ, R, hP, hPinj, hPout, hR, hRZ, hBPR⟩ := hO k X p ι B hB
  obtain ⟨hF1, hF2⟩ := hF X ι B N P σ R hP hPinj hR hBPR
  have hZc : IsClosed (nonSimpleNormalCrossingsLocus B []) :=
    (isOpenSncBoundaryLocus k X p ι B [] hB (fun D hD => absurd hD (by simp))).isClosed_compl
  have hZ₀c : IsClosed (nonSimpleNormalCrossingsLocus P []) :=
    (isOpenSncBoundaryLocus k X p (Fin N) P [] (fun j => (hP j).1) (fun D hD => absurd hD (by simp))).isClosed_compl
  have hZ₀Z : nonSimpleNormalCrossingsLocus P [] ⊆ nonSimpleNormalCrossingsLocus B [] := fun x hx hBx => hx (hF1 x hBx)
  have hPout₀ : ∀ j, ¬ ((P j).support : Set X) ⊆ nonSimpleNormalCrossingsLocus P [] := fun j h => hPout j (h.trans hZ₀Z)
  let F : ι ⊕ ι ⊕ Fin N ⊕ Finset (Fin N) → X.IdealSheafData :=
    Sum.elim B (Sum.elim R (Sum.elim P (fun S => ∏ j ∈ S, P j)))
  have hprod : ∀ S : Finset (Fin N), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ j ∈ S, P j) := fun S => by
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_top
    | insert c S hc ih => rw [Finset.prod_insert hc]; exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul (hP c).1 ih
  have hFc : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F i) := by
    rintro (i | i | j | S)
    · exact hB i
    · exact hR i
    · exact (hP j).1
    · exact hprod S
  obtain ⟨t1, ht1, hs1⟩ := hBL d (hB1 d hT) k X p hdim N P hP hPinj _ F [] hFc (fun D hD => absurd hD (by simp))
  have ht1Z : IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus B []) (BlowupSequenceState.initial F []) t1 := isReachableByAdmissibleBlowups_mono p hZ₀Z ht1
  obtain ⟨i1, i2, i3, -⟩ := admissibleSequenceSmooth k X p _ _ F [] t1 ht1
  obtain ⟨hMc1, hEc1⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p _ _ F [] t1 ht1 hFc (fun D hD => absurd hD (by simp))
  have hEZ1 : ∀ D ∈ t1.Ex, (D.support : Set t1.W) ⊆ t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B [] :=
    exceptionalIdeals_support_subset_preimage p (nonSimpleNormalCrossingsLocus B []) (BlowupSequenceState.initial F []) t1 (fun D hD => (List.not_mem_nil hD).elim) ht1Z
  have hZ1 : IsClosed (t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B []) := hZc.preimage t1.π.continuous
  have hP1 : ∀ j, IsReducedPrimeDivisor (strictTransformReduced t1.π (nonSimpleNormalCrossingsLocus P []) (P j)) := fun j =>
    (hPr k X p _ hZ₀c _ F [] t1 ht1 (Sum.inr (Sum.inr (Sum.inl j))) (hP j) (hPout₀ j)).1
  have hout1 : ∀ j, ¬ ((strictTransformReduced t1.π (nonSimpleNormalCrossingsLocus P []) (P j)).support : Set t1.W) ⊆ t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B [] := fun j h =>
    (hPr k X p _ hZc _ F [] t1 ht1Z (Sum.inr (Sum.inr (Sum.inl j))) (hP j) (hPout j)).2.1 (by
      refine Set.Subset.trans ?_ h
      show ((strictTransformReduced t1.π (nonSimpleNormalCrossingsLocus B []) (P j)).support : Set t1.W) ⊆ _
      rw [support_strictTransformReduced, support_strictTransformReduced]
      exact closure_mono (Set.preimage_mono (Set.sdiff_subset_sdiff_right hZ₀Z)))
  have hshape : ∀ i, ∃ R₁ : t1.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor R₁ ∧
      (R₁.support : Set t1.W) ⊆ t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B [] ∧
      t1.M (Sum.inl i) = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), strictTransformReduced t1.π (nonSimpleNormalCrossingsLocus P []) (P j)) * R₁ := fun i => by
    obtain ⟨G, hG, hGs, hGe⟩ := exists_memberTransforms_eq_prod_strictTransformReduced_mul hPr hMul p (nonSimpleNormalCrossingsLocus P []) hZ₀c F [] t1 ht1 hFc P hP hPout₀
      (fun j => Sum.inr (Sum.inr (Sum.inl j))) (fun S => Sum.inr (Sum.inr (Sum.inr S))) (fun _ => rfl) (fun _ => rfl)
      (Finset.univ.filter (fun j => σ j = i))
    obtain ⟨G', hG', hGs', hGe'⟩ := hMul k X p _ _ F [] t1 ht1 hFc (Sum.inl i)
      (Sum.inr (Sum.inr (Sum.inr (Finset.univ.filter (fun j => σ j = i))))) (Sum.inr (Sum.inl i)) (hBPR i)
    have hRs : ((t1.M (Sum.inr (Sum.inl i))).support : Set t1.W) ⊆ t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B [] :=
      support_memberTransforms_subset_preimage p (nonSimpleNormalCrossingsLocus P []) (nonSimpleNormalCrossingsLocus B []) (BlowupSequenceState.initial F []) t1 (Sum.inr (Sum.inl i)) (fun x hx => by
        have h0 := hRZ i hx
        simp only [BlowupSequenceState.initial, Scheme.Hom.id_base]
        exact h0) ht1
    refine ⟨G * t1.M (Sum.inr (Sum.inl i)) * G', Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul hG (hMc1 _)) hG',
      support_mul_subset (support_mul_subset (hGs.trans (supportUnion_subset hEZ1)) hRs) (hGs'.trans (supportUnion_subset hEZ1)), ?_⟩
    rw [hGe', hGe, mul_assoc, mul_assoc, mul_assoc]
  choose R₁ hR₁c hR₁s hR₁e using hshape
  obtain ⟨t, ht, hsnc⟩ := exists_isReachable_isSimpleNormalCrossingsBoundaryAt hC hE hD hPr (t1.π ≫ p) (t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B []) hZ1 N (fun j => strictTransformReduced t1.π (nonSimpleNormalCrossingsLocus P []) (P j)) ι σ
    (fun i => t1.M (Sum.inl i)) R₁ t1.Ex hP1 hout1 hs1 hR₁c hR₁s hEc1 hEZ1 hR₁e
    (fun a b hab hσ x hx => hF2 a b hab hσ ⟨support_strictTransformReduced_subset t1.π _ (P a) hx.1, support_strictTransformReduced_subset t1.π _ (P b) hx.2⟩)
  have r1 : IsReachableByAdmissibleBlowups p (nonSimpleNormalCrossingsLocus B []) (BlowupSequenceState.initial B []) ⟨t1.W, t1.π, fun i => t1.M (Sum.inl i), t1.Ex⟩ :=
    hProj k X p (nonSimpleNormalCrossingsLocus B []) _ ι Sum.inl F [] t1 ht1Z
  have r2 := admissibleSequenceRebase k X t1.W p t1.π (nonSimpleNormalCrossingsLocus B []) (t1.π.base ⁻¹' nonSimpleNormalCrossingsLocus B []) ι (fun i => t1.M (Sum.inl i)) t1.Ex t subset_rfl ht
  exact ⟨_, Relation.ReflTransGen.trans r1 r2, hsnc⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
