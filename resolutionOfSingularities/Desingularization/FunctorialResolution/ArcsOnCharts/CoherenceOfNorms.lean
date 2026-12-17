import Desingularization.FunctorialResolution.ArcsOnCharts.FractionValues
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ArcsOnCharts

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes

noncomputable section

attribute [local instance] isLocalRing_arcRing

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ]

private lemma hnd_of_mem_adjoin {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) {T : Set K}
    (hT : ∀ x ∈ T, HasNonvanishingDenominator y x) :
    ∀ x ∈ Algebra.adjoin k T, HasNonvanishingDenominator y x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c => exact (fractionValue_algebraMap y c).1
  | add x z _ _ hx hz => exact (fractionValue_add y hx hz).1
  | mul x z _ _ hx hz => exact (fractionValue_mul y hx hz).1

private lemma agree_of_mem_adjoin {A A' : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) (y' : A' →ₐ[k] HahnRing κ)
    {T : Set K} (hT : ∀ x ∈ T, HasNonvanishingDenominator y x ∧ HasNonvanishingDenominator y' x ∧
      fractionValue y x = fractionValue y' x) :
    ∀ x ∈ Algebra.adjoin k T, HasNonvanishingDenominator y x ∧ HasNonvanishingDenominator y' x ∧
      fractionValue y x = fractionValue y' x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c =>
    obtain ⟨h1, h2⟩ := fractionValue_algebraMap y c
    obtain ⟨h1', h2'⟩ := fractionValue_algebraMap y' c
    exact ⟨h1, h1', h2.trans h2'.symm⟩
  | add x z _ _ hx hz =>
    obtain ⟨h1, h2⟩ := fractionValue_add y hx.1 hz.1
    obtain ⟨h1', h2'⟩ := fractionValue_add y' hx.2.1 hz.2.1
    exact ⟨h1, h1', by rw [h2, h2', hx.2.2, hz.2.2]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨h1, h2⟩ := fractionValue_mul y hx.1 hz.1
    obtain ⟨h1', h2'⟩ := fractionValue_mul y' hx.2.1 hz.2.1
    exact ⟨h1, h1', by rw [h2, h2', hx.2.2, hz.2.2]⟩

private lemma agree_inv {A A' : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) (y' : A' →ₐ[k] HahnRing κ) {x : K}
    (hx : HasNonvanishingDenominator y x ∧ HasNonvanishingDenominator y' x ∧ fractionValue y x = fractionValue y' x)
    (h0 : fractionValue y' x ≠ 0) :
    HasNonvanishingDenominator y x⁻¹ ∧ HasNonvanishingDenominator y' x⁻¹ ∧
      fractionValue y x⁻¹ = fractionValue y' x⁻¹ := by
  obtain ⟨h1, h2⟩ := fractionValue_inv y hx.1 (hx.2.2 ▸ h0)
  obtain ⟨h1', h2'⟩ := fractionValue_inv y' hx.2.1 h0
  exact ⟨h1, h1', by rw [h2, h2', hx.2.2]⟩

lemma extensions_agree_on_adjoin {V : Type} (co : V → K) {A A' : Subalgebra k K} (hc : ∀ v, co v ∈ A) (hc' : ∀ v, co v ∈ A')
    (y : A →ₐ[k] HahnRing κ) (y' : A' →ₐ[k] HahnRing κ) (hco : ∀ v, y ⟨_, hc v⟩ = y' ⟨_, hc' v⟩) (vT : V)
    (hyt : y ⟨_, hc vT⟩ ≠ 0) :
    ∀ β ∈ Algebra.adjoin k (Set.range co ∪ {(co vT)⁻¹}), HasNonvanishingDenominator y β ∧ HasNonvanishingDenominator y' β ∧ fractionValue y β = fractionValue y' β := by
  have hgen : ∀ v, HasNonvanishingDenominator y (co v) ∧ HasNonvanishingDenominator y' (co v) ∧
      fractionValue y (co v) = fractionValue y' (co v) := by
    intro v
    have e : fractionValue y (co v) = algebraMap _ _ (y ⟨_, hc v⟩) := fractionValue_of_mem y ⟨_, hc v⟩
    have e' : fractionValue y' (co v) = algebraMap _ _ (y' ⟨_, hc' v⟩) := fractionValue_of_mem y' ⟨_, hc' v⟩
    exact ⟨hasNonvanishingDenominator_of_mem y ⟨_, hc v⟩, hasNonvanishingDenominator_of_mem y' ⟨_, hc' v⟩,
      by rw [e, e', hco v]⟩
  apply agree_of_mem_adjoin y y'
  rintro x (⟨v, rfl⟩ | hx)
  · exact hgen v
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    refine agree_inv y y' (hgen vT) ?_
    have e' : fractionValue y' (co vT) = algebraMap _ _ (y' ⟨_, hc' vT⟩) := fractionValue_of_mem y' ⟨_, hc' vT⟩
    rw [e', ← hco vT]
    exact algebraMap_fractionRing_ne_zero hyt

lemma extension_transfer (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} {A A' B : Subalgebra k K} (y : A →ₐ[k] HahnRing κ)
    (y' : A' →ₐ[k] HahnRing κ) {t : K} (ht' : t ∈ A') (hyt : y' ⟨t, ht'⟩ ≠ 0) (hA'W : _root_.Desingularization.LogRegularModels.spec A' ⊆ W)
    (hBsp : ∀ R ∈ W, t⁻¹ ∈ R → R ∈ _root_.Desingularization.LogRegularModels.spec B) (hag : ∀ β ∈ B, HasNonvanishingDenominator y β ∧ HasNonvanishingDenominator y' β ∧ fractionValue y β = fractionValue y' β) :
    ∀ a : A', HasNonvanishingDenominator y (a : K) ∧ fractionValue y a = algebraMap _ _ (y' a) := by
  classical
  
  have hker : (RingHom.ker (y' : A' →+* HahnRing κ)).IsPrime := RingHom.ker_isPrime _
  have hRA' : _root_.Desingularization.LogRegularModels.localizationAt A' (RingHom.ker (y' : A' →+* HahnRing κ)) ∈
      _root_.Desingularization.LogRegularModels.spec A' := ⟨_, hker, rfl⟩
  have htinv : t⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A'
      (RingHom.ker (y' : A' →+* HahnRing κ)) :=
    Algebra.subset_adjoin (Or.inr ⟨⟨t, ht'⟩, by simpa [RingHom.mem_ker] using hyt, rfl⟩)
  obtain ⟨q, hq, hRq⟩ := hBsp _ (hA'W hRA') htinv
  
  have hndR : ∀ x ∈ _root_.Desingularization.LogRegularModels.localizationAt A'
      (RingHom.ker (y' : A' →+* HahnRing κ)), HasNonvanishingDenominator y' x := by
    apply hnd_of_mem_adjoin y'
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hasNonvanishingDenominator_of_mem y' ⟨x, hx⟩
    · have hb0 : y' b ≠ 0 := by simpa [RingHom.mem_ker] using hb
      refine (fractionValue_inv y' (hasNonvanishingDenominator_of_mem y' b) ?_).1
      rw [fractionValue_of_mem y' b]
      exact algebraMap_fractionRing_ne_zero hb0
  
  have hden : ∀ s : B, s ∉ q → fractionValue y' (s : K) ≠ 0 := by
    intro s hs
    have hsinv : (s : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A'
        (RingHom.ker (y' : A' →+* HahnRing κ)) := by
      rw [hRq]
      exact Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
    have hs0 : (s : K) ≠ 0 := by
      intro h
      apply hs
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.zero_mem
    obtain ⟨_, hmul⟩ := fractionValue_mul y' (hag s s.2).2.1 (hndR _ hsinv)
    rw [mul_inv_cancel₀ hs0, fractionValue_one] at hmul
    exact left_ne_zero_of_mul_eq_one hmul.symm
  have haR : ∀ a : A', (a : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt B q := by
    intro a
    rw [← hRq]
    exact Algebra.subset_adjoin (Or.inl a.2)
  have hagR : ∀ x ∈ _root_.Desingularization.LogRegularModels.localizationAt B q,
      HasNonvanishingDenominator y x ∧ HasNonvanishingDenominator y' x ∧ fractionValue y x = fractionValue y' x := by
    apply agree_of_mem_adjoin y y'
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hag x hx
    · exact agree_inv y y' (hag s s.2) (hden s hs)
  intro a
  obtain ⟨h1, _, h3⟩ := hagR _ (haR a)
  exact ⟨h1, h3.trans (fractionValue_of_mem y' a)⟩

lemma norm_le_of_extension (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {A A' : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAW : _root_.Desingularization.LogRegularModels.spec A ⊆ W) (hA'W : _root_.Desingularization.LogRegularModels.spec A' ⊆ W) (y : A →ₐ[k] HahnRing κ)
    (y' : A' →ₐ[k] HahnRing κ) (H : ∀ a : A', HasNonvanishingDenominator y (a : K) ∧ fractionValue y a = algebraMap _ _ (y' a)) :
    setNorm y' {a : A' | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A'} ≤ setNorm y {a : A | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A} := by
  classical
  
  have hD₀ := valuationSubalgebra_dominates y y
    (fun a => ⟨hasNonvanishingDenominator_of_mem y a, fractionValue_of_mem y a⟩)
  have hD₁ := valuationSubalgebra_dominates y y' H
  have hloc : IsLocalRing (valuationSubalgebra y) := hB.loc_iff.1 (valuationSubalgebra_isLocal y)
  obtain ⟨O, hVO⟩ := LocalSubring.exists_le_valuationSubring
    ({ toSubring := (valuationSubalgebra y).toSubring, isLocalRing := hloc } : LocalSubring K)
  obtain ⟨hle, hlocal⟩ := LocalSubring.le_def.1 hVO
  let O' : Subalgebra k K :=
    { O.toSubring with algebraMap_mem' := fun c => hle ((valuationSubalgebra y).algebraMap_mem c) }
  have hdom : ∀ R : Subalgebra k K, _root_.Desingularization.LogRegularModels.Dominates (valuationSubalgebra y) R →
      _root_.Desingularization.LogRegularModels.Dominates O' R := by
    intro R hR
    refine ⟨fun x hx => hle (hR.1 hx), fun f hf => ?_⟩
    obtain ⟨hfV, hfnu⟩ := hR.2 hf
    refine ⟨hle hfV, fun ⟨_, hf0, hfi⟩ => hfnu ⟨hfV, hf0, ?_⟩⟩
    have hu : IsUnit (Subring.inclusion hle (⟨f, hfV⟩ : (valuationSubalgebra y).toSubring)) := by
      refine ⟨⟨Subring.inclusion hle ⟨f, hfV⟩, ⟨f⁻¹, hfi⟩, ?_, ?_⟩, rfl⟩ <;>
        exact Subtype.ext (by simp [hf0])
    obtain ⟨b, hb⟩ := (hlocal.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : K) = 1 := congrArg Subtype.val hb
    rw [inv_eq_of_mul_eq_one_right hb']
    exact b.2
  
  have hsep := hW.2 _ (hAW ⟨centerIdeal y, inferInstance, rfl⟩) _ (hA'W ⟨centerIdeal y', inferInstance, rfl⟩) O'
    (fun x => O.mem_or_inv_mem x) (hdom _ hD₀) (hdom _ hD₁)
  
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hAW
  have hbdd : BddAbove ((fun a => hahnNorm (y a)) ''
      {a : A | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A}) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  have hM0 : 0 ≤ setNorm y {a : A | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A} :=
    Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_nonneg _)
  have hSM : ∀ s (hs : s ∈ S), hahnNorm (y ⟨s, hSA hs⟩) ≤
      setNorm y {a : A | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A} := by
    intro s hs
    refine le_csSup hbdd ⟨⟨s, hSA hs⟩, ⟨hSA hs, fun R hR => ?_⟩, rfl⟩
    rw [hJS R hR]
    exact Submodule.subset_span hs
  
  have hspan : ∀ x ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A (centerIdeal y)) S,
      HasNonvanishingDenominator y x ∧ ∃ o : HahnRing κ, fractionValue y x = algebraMap _ _ o ∧
        hahnNorm o ≤ setNorm y {a : A | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      exact ⟨hasNonvanishingDenominator_of_mem y ⟨s, hSA hs⟩, _, fractionValue_of_mem y ⟨s, hSA hs⟩, hSM s hs⟩
    | zero =>
      have h0 : HasNonvanishingDenominator y ((0 : A) : K) := hasNonvanishingDenominator_of_mem y 0
      refine ⟨by simpa using h0, 0, by rw [fractionValue_zero, map_zero], ?_⟩
      rw [HahnNorm.hahnNorm_zero]
      exact hM0
    | add x z _ _ hx hz =>
      obtain ⟨h1, h2⟩ := fractionValue_add y hx.1 hz.1
      obtain ⟨o, ho, hoM⟩ := hx.2
      obtain ⟨o', ho', hoM'⟩ := hz.2
      exact ⟨h1, o + o', by rw [h2, ho, ho', map_add],
        (HahnNorm.hahnNorm_add_le_max o o').trans (max_le hoM hoM')⟩
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      obtain ⟨hr, or, hor⟩ := (mem_valuationSubalgebra y).1 (hD₀.1 r.2)
      obtain ⟨h1, h2⟩ := fractionValue_mul y hr hx.1
      obtain ⟨o, ho, hoM⟩ := hx.2
      refine ⟨h1, or * o, by rw [h2, hor, ho, map_mul], ?_⟩
      rw [HahnNorm.hahnNorm_mul]
      exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg o) (HahnNorm.hahnNorm_le_one or)).trans hoM
  unfold setNorm
  refine Real.sSup_le ?_ hM0
  rintro _ ⟨a, ha, rfl⟩
  have haJ : (a : K) ∈ J (_root_.Desingularization.LogRegularModels.localizationAt A (centerIdeal y)) := by
    rw [hsep]
    exact ha.2 _ ⟨centerIdeal y', inferInstance, rfl⟩
  rw [hJS _ ⟨centerIdeal y, inferInstance, rfl⟩] at haJ
  obtain ⟨-, o, ho, hoM⟩ := hspan _ haJ
  have hoa : o = y' a := algebraMap_fractionRing_injective (ho.symm.trans (H a).2)
  show hahnNorm (y' a) ≤ _
  rw [← hoa]
  exact hoM

end

section

open Desingularization.FunctorialResolution.JetTubes

variable {k : Type u} [Field k] {A₀ K₀ : Type u} [CommRing A₀] [Algebra k A₀] [CommRing K₀] [Algebra A₀ K₀]
  {Q : Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A₀ K₀} {q m : ℕ} [IsDomain (Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]

theorem norms_coherent_of_cover (S : JetSetup k A₀ K₀ Q q m) (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) {ι : Type}
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ _root_.Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X)
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i)
    (hB1 : ∀ R ∈ F.X, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R → ∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ _root_.Desingularization.LogRegularModels.spec B)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X J) : S.SupNormsCoherent Ach hco J := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  intro κ _ _ _ i i' y y' hagree hpos _
  have hyt : y ⟨_, hco i (Sum.inr (Sum.inl ()))⟩ ≠ 0 := by
    intro h
    rw [h, HahnNorm.hahnNorm_zero] at hpos
    exact lt_irrefl _ hpos
  have hyt' : y' ⟨_, hco i' (Sum.inr (Sum.inl ()))⟩ ≠ 0 := by
    rw [← hagree]
    exact hyt
  have hBsp : ∀ R ∈ F.X, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R →
      R ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹})) := by
    intro R hR ht
    obtain ⟨B, rfl, hRB⟩ := hB1 R hR ht
    exact hRB
  have hag := extensions_agree_on_adjoin S.ambientCoordinate (hco i) (hco i') y y' hagree _ hyt
  have hag' := extensions_agree_on_adjoin S.ambientCoordinate (hco i') (hco i) y' y
    (fun v => (hagree v).symm) _ hyt'
  have H := extension_transfer hB y y' (hco i' _) hyt' (hA i').2 hBsp hag
  have H' := extension_transfer hB y' y (hco i _) hyt (hA i).2 hBsp hag'
  exact le_antisymm (norm_le_of_extension hB F.var hJ (hA i').1 (hA i').2 (hA i).2 y' y H')
    (norm_le_of_extension hB F.var hJ (hA i).1 (hA i).2 (hA i').2 y y' H)

end

end

end Desingularization.FunctorialResolution.ArcsOnCharts
