import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncBoundaryPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncOfNormalCrossingsPosition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.NormalCrossingsPositionOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.StrictTransformPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceExtension
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace MemberTransformProduct

theorem isLocallyGeneratedByNonZeroDivisor_top {Y : Scheme.{u}} : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (⊤ : Y.IdealSheafData) :=
  Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_top

theorem isLocallyGeneratedByNonZeroDivisor_mul {Y : Scheme.{u}} {I J : Y.IdealSheafData} (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I)
    (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I * J) :=
  Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul hI hJ

theorem isLocallyGeneratedByNonZeroDivisor_prod {Y : Scheme.{u}} {α : Type} (s : Finset α) (F : α → Y.IdealSheafData)
    (h : ∀ a ∈ s, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F a)) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ a ∈ s, F a) := by
  induction s using Finset.induction_on with
  | empty => exact isLocallyGeneratedByNonZeroDivisor_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isLocallyGeneratedByNonZeroDivisor_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem support_mul_subset {Y : Scheme.{u}} {I J : Y.IdealSheafData} {T : Set Y} (hI : (I.support : Set Y) ⊆ T)
    (hJ : (J.support : Set Y) ⊆ T) : ((I * J).support : Set Y) ⊆ T := by
  rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
  exact Set.union_subset hI hJ

theorem support_prod_subset {Y : Scheme.{u}} {α : Type} (s : Finset α) (F : α → Y.IdealSheafData) (T : Set Y)
    (h : ∀ a ∈ s, ((F a).support : Set Y) ⊆ T) : ((∏ a ∈ s, F a).support : Set Y) ⊆ T := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top,
      TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset T
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact support_mul_subset (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul_le_left {Y : Scheme.{u}} (I J : Y.IdealSheafData) : I * J ≤ I := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  exact (Ideal.mul_le_left : I.ideal U * J.ideal U ≤ I.ideal U)

theorem eq_top_of_dvd_top {Y : Scheme.{u}} {I : Y.IdealSheafData} (h : I ∣ ⊤) : I = ⊤ := by
  obtain ⟨J, hJ⟩ := h
  exact top_le_iff.1 (hJ ▸ mul_le_left I J)

theorem mem_supportUnion {X : Scheme.{u}} (Ex : List X.IdealSheafData) (x : X) :
    x ∈ supportUnion Ex ↔ ∃ D ∈ Ex, x ∈ (D.support : Set X) := by
  unfold supportUnion
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨Ex.get j, List.get_mem _ _, hj⟩
  · rintro ⟨D, hD, hx⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hD
    exact ⟨j, hx⟩

theorem isReachableByAdmissibleBlowups_mono {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) {Z Z' : Set X} (h : Z ⊆ Z')
    {ι : Type} {s t : BlowupSequenceState X ι} (hr : IsReachableByAdmissibleBlowups p Z s t) : IsReachableByAdmissibleBlowups p Z' s t := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨C, f, h1, h2, h3, h4⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨C, f, h1, h2, h3.trans (Set.preimage_mono h), h4⟩

theorem toBase_mem_support_of_mem_support_memberTransforms {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι) (h : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) (i : ι) :
    ∀ w : t.W, w ∈ (t.M i).support → t.π.base w ∈ (M i).support := by
  induction h with
  | refl => exact fun w hw => hw
  | @tail s t hs hst ih =>
    obtain ⟨C, f, -, -, -, hπ, hM, -⟩ := hst
    intro w hw
    have h1 := ih (f.base w) (PrincipalizationInvariant.mem_support_of_isPrincipalTransform (hM i) w hw)
    rw [hπ]
    exact h1

theorem exists_memberTransforms_eq_prod_mul_of_eq_prod (hMul : AdmissibleSequenceTransformMul.{u}) {α : Type} (s : Finset α) :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
      [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
      (t : BlowupSequenceState X ι), IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t → (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) →
      (∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) → ∀ (i₀ : ι) (g : α → ι), M i₀ = ∏ a ∈ s, M (g a) →
      ∃ G : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t.W) ⊆ supportUnion t.Ex ∧
        t.M i₀ = (∏ a ∈ s, t.M (g a)) * G := by
  induction s using Finset.induction_on with
  | empty =>
    intro k _ _ X p _ _ _ Z ι M Ex t ht hM hEx i₀ g h
    refine ⟨t.M i₀, (admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p Z ι M Ex t ht hM hEx).1 i₀, ?_, by simp⟩
    intro w hw
    have h1 := toBase_mem_support_of_mem_support_memberTransforms p Z M Ex t ht i₀ w hw
    rw [h, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top] at h1
    exact h1.elim
  | insert a s ha ih =>
    intro k _ _ X p _ _ _ Z ι M Ex t ht hM hEx i₀ g h
    rw [Finset.prod_insert ha] at h
    have hQ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ b ∈ s, M (g b)) := isLocallyGeneratedByNonZeroDivisor_prod _ _ fun b _ => hM _
    obtain ⟨N', hN'⟩ := admissibleSequenceCarriesDivisors_of_smooth admissibleSequenceSmooth existsPrincipalTransform k X p Z ι Unit M Ex t ht (fun _ => ∏ b ∈ s, M (g b)) (fun _ => hQ)
    have hM' : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim M (fun _ : Unit => ∏ b ∈ s, M (g b)) i) := by
      rintro (i | _)
      · exact hM i
      · exact hQ
    obtain ⟨G₁, hG₁, hs₁, e₁⟩ := hMul k X p Z (ι ⊕ Unit) _ Ex _ hN' hM' (Sum.inl i₀) (Sum.inl (g a)) (Sum.inr ()) h
    obtain ⟨G₂, hG₂, hs₂, e₂⟩ := ih k X p Z (ι ⊕ Unit) _ Ex _ hN' hM' hEx (Sum.inr ()) (fun b => Sum.inl (g b)) rfl
    refine ⟨G₂ * G₁, isLocallyGeneratedByNonZeroDivisor_mul hG₂ hG₁, support_mul_subset hs₂ hs₁, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at e₁ e₂
    rw [Finset.prod_insert ha, e₁, e₂]
    simp only [mul_assoc]

theorem exists_memberTransforms_eq_prod_mul_mul_of_eq_prod_mul (hMul : AdmissibleSequenceTransformMul.{u}) {α : Type} (s : Finset α)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι) (ht : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) (hM : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i))
    (hEx : ∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) (i₀ i₁ : ι) (g : α → ι) (h : M i₀ = (∏ a ∈ s, M (g a)) * M i₁) :
    ∃ G : t.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t.W) ⊆ supportUnion t.Ex ∧
      t.M i₀ = (∏ a ∈ s, t.M (g a)) * t.M i₁ * G := by
  have hQ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ b ∈ s, M (g b)) := isLocallyGeneratedByNonZeroDivisor_prod _ _ fun b _ => hM _
  obtain ⟨N', hN'⟩ := admissibleSequenceCarriesDivisors_of_smooth admissibleSequenceSmooth existsPrincipalTransform k X p Z ι Unit M Ex t ht (fun _ => ∏ b ∈ s, M (g b)) (fun _ => hQ)
  have hM' : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim M (fun _ : Unit => ∏ b ∈ s, M (g b)) i) := by
    rintro (i | _)
    · exact hM i
    · exact hQ
  obtain ⟨G₁, hG₁, hs₁, e₁⟩ := hMul k X p Z (ι ⊕ Unit) _ Ex _ hN' hM' (Sum.inl i₀) (Sum.inr ()) (Sum.inl i₁) h
  obtain ⟨G₂, hG₂, hs₂, e₂⟩ :=
    exists_memberTransforms_eq_prod_mul_of_eq_prod hMul s k X p Z (ι ⊕ Unit) _ Ex _ hN' hM' hEx (Sum.inr ()) (fun b => Sum.inl (g b)) rfl
  refine ⟨G₂ * G₁, isLocallyGeneratedByNonZeroDivisor_mul hG₂ hG₁, support_mul_subset hs₂ hs₁, ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr] at e₁ e₂
  rw [e₁, e₂]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem isSimpleNormalCrossingsBoundaryAt_top_append_of_sumElim {W : Scheme.{u}} {ι : Type} (Mm : ι → W.IdealSheafData) (L E : List W.IdealSheafData)
    (hL : ∀ D ∈ L, D = ⊤) (w : W) (h : IsSimpleNormalCrossingsBoundaryAt (Sum.elim Mm (fun e : Fin E.length => E.get e)) [] w) :
    IsSimpleNormalCrossingsBoundaryAt Mm (L ++ E) w := by
  have hlen : (L ++ E).length = L.length + E.length := List.length_append
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := (ι ⊕ Fin E.length) ⊕ Fin ([] : List W.IdealSheafData).length)
    (Sum.elim (fun i => some (Sum.inl (Sum.inl i))) (fun m => if hm : m.1 < L.length then none
          else some (Sum.inl (Sum.inr ⟨m.1 - L.length, by have := m.2; omega⟩)))) ?_ ?_ ?_ h
  · rintro (i | m) (i' | m') c h1 h2 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    · simp only [Option.some.injEq] at h1 h2
      subst h1
      simp only [Sum.inl.injEq] at h2
      rw [h2]
    · simp only [Option.some.injEq] at h1
      subst h1
      split_ifs at h2
      simp at h2
    · simp only [Option.some.injEq] at h2
      subst h2
      split_ifs at h1
      simp at h1
    · split_ifs at h1 h2 with a1 a2
      simp only [Option.some.injEq] at h1 h2
      subst h1
      simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h2
      congr 1
      apply Fin.ext
      omega
  · rintro (i | m) h1 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1
    · simp at h1
    · split_ifs at h1 with a1
      simp only [Sum.elim_inr, List.get_eq_getElem]
      rw [List.getElem_append_left a1, hL _ (List.getElem_mem a1), PrincipalizationInvariant.stalkIdeal_top]
  · rintro (i | m) c h1 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1
    · simp only [Option.some.injEq] at h1
      subst h1
      rfl
    · split_ifs at h1 with a1
      simp only [Option.some.injEq] at h1
      subst h1
      simp only [Sum.elim_inl, Sum.elim_inr, List.get_eq_getElem]
      rw [List.getElem_append_right (by omega)]

end MemberTransformProduct

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.MemberTransformProduct in
theorem principalizeInnerDivisor_of_admissibleSequence (hMul : AdmissibleSequenceTransformMul.{u}) (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hBun : AdmissibleSequenceBundleExceptional.{u}) (hProj : AdmissibleSequenceReindex.{u})
    (hSub : SncBoundaryOfDivisorsOfMembers.{u}) : PrincipalizeInnerDivisor.{u} := by
  intro k _ _ X p _ _ _ Z hZ N P ι _ σ M R Ex hP hPZ hsnc hR hRZ hEx hExZ hM
  have : Fintype ι := Fintype.ofFinite ι
  have hA : ∀ c, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim R (fun e : Fin Ex.length => Ex.get e) c) := by
    rintro (i | e)
    · exact hR i
    · exact hEx _ (List.get_mem _ _)
  have hAZ : ∀ c, ((Sum.elim R (fun e : Fin Ex.length => Ex.get e) c).support : Set X) ⊆ Z := by
    rintro (i | e)
    · exact hRZ i
    · exact hExZ _ (List.get_mem _ _)
  obtain ⟨D, hDdef⟩ : ∃ D : X.IdealSheafData, D = ∏ c, Sum.elim R (fun e : Fin Ex.length => Ex.get e) c := ⟨_, rfl⟩
  have hD : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D := hDdef ▸ isLocallyGeneratedByNonZeroDivisor_prod _ _ fun c _ => hA c
  have hDZ : (D.support : Set X) ⊆ Z := hDdef ▸ support_prod_subset _ _ Z fun c _ => hAZ c
  have hint : interior (D.support : Set X) = ∅ :=
    interior_eq_empty_iff_dense_compl.2 (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hD)
  have hMc : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i) := fun i => by
    rw [hM i]
    exact isLocallyGeneratedByNonZeroDivisor_mul (isLocallyGeneratedByNonZeroDivisor_prod _ _ fun j _ => (hP j).1) (hR i)
  obtain ⟨F, hFdef⟩ : ∃ F : (ι ⊕ Fin Ex.length) ⊕ (ι ⊕ Unit) → X.IdealSheafData,
      F = Sum.elim (Sum.elim M (fun e => Ex.get e)) (Sum.elim R (fun _ => D)) := ⟨_, rfl⟩
  have hF : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F j) := by
    rw [hFdef]
    rintro ((i | e) | (i | _))
    · exact hMc i
    · exact hEx _ (List.get_mem _ _)
    · exact hR i
    · exact hD
  obtain ⟨t₀, hr₀, hb₀, -, hs₀, htop₀⟩ := principalizationWithSncBoundary_of_principalTransform snc_of_isSimpleNormalCrossingsPosition isSimpleNormalCrossingsPositionOfSnc strictTransform_isPrincipalTransform existsPrincipalTransform principalTransformUnique admissibleSequenceSmooth k X p D hint
    (Fin N) P (fun j => (hP j).1) hsnc ((ι ⊕ Fin Ex.length) ⊕ (ι ⊕ Unit)) F hF
  have hr : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (Sum.elim P F) []) t₀ := isReachableByAdmissibleBlowups_mono p hDZ hr₀
  have hall : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim P F i) := by
    rintro (j | j)
    · exact (hP j).1
    · exact hF j
  have hnil : ∀ D ∈ ([] : List X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D := by simp
  obtain ⟨-, hEx₀⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p Z _ _ _ t₀ hr hall hnil
  have hDt : t₀.M (Sum.inr (Sum.inr (Sum.inr ()))) = ⊤ := htop₀ _ (by rw [hFdef]; rfl)
  have hAt : ∀ c : ι ⊕ Fin Ex.length, t₀.M (Sum.elim (fun i => Sum.inr (Sum.inr (Sum.inl i)))
      (fun e => Sum.inr (Sum.inl (Sum.inr e))) c) = ⊤ := by
    obtain ⟨G, -, -, e⟩ := exists_memberTransforms_eq_prod_mul_of_eq_prod hMul Finset.univ k X p Z _ _ _ t₀ hr hall hnil (Sum.inr (Sum.inr (Sum.inr ())))
      (Sum.elim (fun i => Sum.inr (Sum.inr (Sum.inl i))) (fun e => Sum.inr (Sum.inl (Sum.inr e)))) (by
        rw [hFdef]
        refine hDdef.trans (Finset.prod_congr rfl ?_)
        rintro (i | e) - <;> rfl)
    intro c
    rw [hDt] at e
    exact eq_top_of_dvd_top (e ▸ Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)) G)
  have hRt : ∀ i, t₀.M (Sum.inr (Sum.inr (Sum.inl i))) = ⊤ := fun i => hAt (Sum.inl i)
  have hEt : ∀ e, t₀.M (Sum.inr (Sum.inl (Sum.inr e))) = ⊤ := fun e => hAt (Sum.inr e)
  have hG : ∀ i, ∃ G : t₀.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G ∧ (G.support : Set t₀.W) ⊆ supportUnion t₀.Ex ∧
      t₀.M (Sum.inr (Sum.inl (Sum.inl i))) =
        (∏ j ∈ Finset.univ.filter (fun j => σ j = i), t₀.M (Sum.inl j)) * t₀.M (Sum.inr (Sum.inr (Sum.inl i))) * G :=
    fun i => exists_memberTransforms_eq_prod_mul_mul_of_eq_prod_mul hMul _ k X p Z _ _ _ t₀ hr hall hnil (Sum.inr (Sum.inl (Sum.inl i))) (Sum.inr (Sum.inr (Sum.inl i)))
      (fun j => Sum.inl j) (by rw [hFdef]; exact hM i)
  choose G hGc hGs hGe using hG
  have hS : ∀ j, IsReducedPrimeDivisor (strictTransformReduced t₀.π Z (P j)) ∧ ∃ G' : t₀.W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor G' ∧
      (G'.support : Set t₀.W) ⊆ supportUnion t₀.Ex ∧ t₀.M (Sum.inl j) = strictTransformReduced t₀.π Z (P j) * G' := fun j => by
    obtain ⟨h1, -, h3⟩ := hPr k X p Z hZ _ _ _ t₀ hr (Sum.inl j) (hP j) (hPZ j)
    exact ⟨h1, h3⟩
  choose hSp G' hG'c hG's hG'e using hS
  have hfin := hBun k X p Z ι M Ex _ (by
    have := hProj k X p Z _ (ι ⊕ Fin Ex.length) (fun c => Sum.inr (Sum.inl c)) (Sum.elim P F) [] t₀ hr
    rw [hFdef] at this
    exact this)
  have hLtop : ∀ D ∈ List.ofFn (fun e : Fin Ex.length => t₀.M (Sum.inr (Sum.inl (Sum.inr e)))), D = ⊤ := by
    intro D hD
    rw [List.mem_ofFn] at hD
    obtain ⟨e, rfl⟩ := hD
    exact hEt e
  have hsub : supportUnion t₀.Ex ⊆
      supportUnion (List.ofFn (fun e : Fin Ex.length => t₀.M (Sum.inr (Sum.inl (Sum.inr e)))) ++ t₀.Ex) := by
    intro w hw
    rw [mem_supportUnion] at hw ⊢
    obtain ⟨D, hD, hw⟩ := hw
    exact ⟨D, List.mem_append_right _ hD, hw⟩
  refine ⟨_, fun i => (∏ j ∈ Finset.univ.filter (fun j => σ j = i), G' j) * G i, hfin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    refine isSimpleNormalCrossingsBoundaryAt_top_append_of_sumElim _ _ _ hLtop w ?_
    refine hSub t₀.W (Fin N) (Fin N ⊕ Fin t₀.Ex.length) (fun i => t₀.M (Sum.inl i)) t₀.Ex _ id Function.injective_id
      ?_ ?_ w (hb₀ w)
    · rintro (j | e)
      · exact (hSp j).1
      · exact hEx₀ _ (List.get_mem _ _)
    · rintro (j | e)
      · simp only [id, Sum.elim_inl]
        rw [hG'e j]
        exact mul_le_left _ _
      · exact le_rfl
  · intro D hD
    rcases List.mem_append.1 hD with h | h
    · rw [hLtop D h]
      exact isLocallyGeneratedByNonZeroDivisor_top
    · exact hEx₀ D h
  · intro D' hD'
    rcases List.mem_append.1 hD' with h | h
    · rw [hLtop D' h, Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
      exact Set.empty_subset _
    · intro w hw
      have h1 : w ∈ t₀.π.base ⁻¹' (D.support : Set X) := by
        rw [hs₀]
        exact (mem_supportUnion t₀.Ex w).2 ⟨D', h, hw⟩
      exact hDZ h1
  · exact fun i => isLocallyGeneratedByNonZeroDivisor_mul (isLocallyGeneratedByNonZeroDivisor_prod _ _ fun j _ => hG'c j) (hGc i)
  · exact fun i => (support_mul_subset (support_prod_subset _ _ _ fun j _ => hG's j) (hGs i)).trans hsub
  · intro i
    change t₀.M (Sum.inr (Sum.inl (Sum.inl i))) = _
    rw [hGe i, hRt i, Scheme.IdealSheafData.mul_top, Finset.prod_congr rfl (fun j _ => hG'e j),
      Finset.prod_mul_distrib, mul_assoc]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
