import Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapNormality
import Desingularization.FunctorialResolution.SmoothPairIndependence.MaximalNormGenerators
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementNearPoints
import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterionIntegralClosure
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidFoundations
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.LocalDimension.LocalDimension
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution
open scoped TensorProduct

noncomputable section

section

theorem coe_mem_span_of_mem_ideal_span {B L : Type u} [CommRing B] [CommRing L] [Algebra B L] (Dv : Subalgebra B L) (S : Set L)
    {z : Dv} (hz : z ∈ Ideal.span {z : Dv | (z : L) ∈ S}) : (z : L) ∈ Submodule.span Dv S := by
  have key : ∀ w ∈ Ideal.span {z : Dv | (z : L) ∈ S}, (w : L) ∈ Submodule.span Dv S := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => simp
    | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      change ((a * x : Dv) : L) ∈ Submodule.span Dv S
      rw [Subalgebra.coe_mul]
      exact Submodule.smul_mem _ a hx
  exact key z hz

theorem span_eq_of_ideal_span_eq {B L : Type u} [CommRing B] [CommRing L] [Algebra B L] (Dv : Subalgebra B L)
    {S₁ S₂ : Set L} (h₁ : S₁ ⊆ Dv) (h₂ : S₂ ⊆ Dv)
    (h : Ideal.span {z : Dv | (z : L) ∈ S₁} = Ideal.span {z : Dv | (z : L) ∈ S₂}) :
    Submodule.span Dv S₁ = Submodule.span Dv S₂ := by
  have aux : ∀ {T₁ T₂ : Set L}, T₁ ⊆ Dv → Ideal.span {z : Dv | (z : L) ∈ T₁} = Ideal.span {z : Dv | (z : L) ∈ T₂} →
      Submodule.span Dv T₁ ≤ Submodule.span Dv T₂ := by
    intro T₁ T₂ hT e
    rw [Submodule.span_le]
    intro x hx
    have hmem : (⟨x, hT hx⟩ : Dv) ∈ Ideal.span {z : Dv | (z : L) ∈ T₂} := by
      rw [← e]; exact Ideal.subset_span hx
    exact coe_mem_span_of_mem_ideal_span Dv T₂ hmem
  exact le_antisymm (aux h₁ h) (aux h₂ h.symm)

theorem exists_mem_ideal_of_mem_span {A K B L : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing L]
    [Algebra B L] (X : Subalgebra A K) (G : Set K) (φ : K →+* L) (Dv : Subalgebra B L) (hX : ∀ f ∈ X, φ f ∈ Dv)
    (hG : G ⊆ X) {x : K} (hx : x ∈ Submodule.span X G) :
    ∃ z ∈ Ideal.span {z : Dv | (z : L) ∈ φ '' G}, (z : L) = φ x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨⟨φ x, hX x (hG hx)⟩, Ideal.subset_span ⟨x, hx, rfl⟩, rfl⟩
  | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z₁, h₁, e₁⟩ := hx
    obtain ⟨z₂, h₂, e₂⟩ := hy
    exact ⟨z₁ + z₂, Ideal.add_mem _ h₁ h₂, by simp [e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨z, hz, e⟩ := hx
    refine ⟨⟨φ a, hX a a.2⟩ * z, Ideal.mul_mem_left _ _ hz, ?_⟩
    simp [e, Subalgebra.smul_def]

theorem norm_ideal_span_eq_sSup {k κ P : Type u} [Field k] [Field κ] [Algebra k κ] [CommRing P] [Algebra k P] {T : P}
    (y : HahnArc k κ P T) (S : Set P) :
    supNorm y (Ideal.span S : Set P) = sSup ((fun a => hahnNorm (y.toAlgHom a)) '' S) := by
  classical
  unfold supNorm
  have hspan : ∀ r : ℝ, 0 ≤ r → (∀ a ∈ S, hahnNorm (y.toAlgHom a) ≤ r) →
      ∀ a ∈ Ideal.span S, hahnNorm (y.toAlgHom a) ≤ r := by
    intro r hr h a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => rw [map_zero, HahnNorm.hahnNorm_zero]; exact hr
    | add x z _ _ hx hz =>
      rw [map_add]; exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hz)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
      calc hahnNorm (y.toAlgHom c) * hahnNorm (y.toAlgHom x) ≤ 1 * hahnNorm (y.toAlgHom x) :=
            mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one _) (HahnNorm.hahnNorm_nonneg _)
        _ ≤ r := by rw [one_mul]; exact hx
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    rw [Set.image_empty, Real.sSup_empty, Ideal.span_empty, Submodule.bot_coe, Set.image_singleton, map_zero,
      HahnNorm.hahnNorm_zero, csSup_singleton]
  · have hbS : BddAbove ((fun a => hahnNorm (y.toAlgHom a)) '' S) :=
      ⟨1, by rintro _ ⟨a, _, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
    have hbI : BddAbove ((fun a => hahnNorm (y.toAlgHom a)) '' (Ideal.span S : Set P)) :=
      ⟨1, by rintro _ ⟨a, _, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
    obtain ⟨s0, hs0⟩ := hS
    have h0 : 0 ≤ sSup ((fun a => hahnNorm (y.toAlgHom a)) '' S) :=
      (HahnNorm.hahnNorm_nonneg _).trans (le_csSup hbS ⟨s0, hs0, rfl⟩)
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ ⟨s0, Ideal.subset_span hs0⟩) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hspan _ h0 (fun b hb => le_csSup hbS ⟨b, hb, rfl⟩) a ha
    · exact csSup_le_csSup hbI (Set.Nonempty.image _ ⟨s0, hs0⟩) (Set.image_mono Ideal.subset_span)

end

section

variable {B L Bs L' : Type u} [CommRing B] [CommRing L] [Algebra B L] [CommRing Bs] [CommRing L'] [Algebra Bs L']
  [Algebra B Bs] (s : B) [IsLocalization.Away s Bs] (ψ : L →+* L')
  (hψ : ∀ x : B, ψ (algebraMap B L x) = algebraMap Bs L' (algebraMap B Bs x))

include hψ in
theorem span_eq_away_of_mul_mem (U S₁ S₂ : Set L)
    (h₁ : ∀ x ∈ S₁, algebraMap B L s * x ∈ Submodule.span (Algebra.adjoin B U) S₂)
    (h₂ : ∀ x ∈ S₂, algebraMap B L s * x ∈ Submodule.span (Algebra.adjoin B U) S₁) :
    Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₁) = Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₂) := by
  have hunit : IsUnit (algebraMap Bs L' (algebraMap B Bs s)) :=
    (IsLocalization.Away.algebraMap_isUnit s).map _
  have aux : ∀ {T₁ T₂ : Set L}, (∀ x ∈ T₁, algebraMap B L s * x ∈ Submodule.span (Algebra.adjoin B U) T₂) →
      Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' T₁) ≤ Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' T₂) := by
    intro T₁ T₂ hT
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := map_mem_span ψ hψ U T₂ (hT x hx)
    rw [map_mul, hψ] at h1
    obtain ⟨v, hv⟩ := hunit.exists_left_inv
    have hvmem : v ∈ Algebra.adjoin Bs (ψ '' U) := by
      obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Bs) s).exists_left_inv
      have : v = algebraMap Bs L' w := by
        have e2 : algebraMap Bs L' w * algebraMap Bs L' (algebraMap B Bs s) = 1 := by rw [← map_mul, hw, map_one]
        calc v = v * (algebraMap Bs L' (algebraMap B Bs s) * algebraMap Bs L' w) := by
                rw [mul_comm (algebraMap Bs L' _), e2, mul_one]
          _ = algebraMap Bs L' w := by rw [← mul_assoc, hv, one_mul]
      rw [this]; exact Subalgebra.algebraMap_mem _ w
    have h2 := Submodule.smul_mem _ (⟨v, hvmem⟩ : Algebra.adjoin Bs (ψ '' U)) h1
    have e : (⟨v, hvmem⟩ : Algebra.adjoin Bs (ψ '' U)) • (algebraMap Bs L' (algebraMap B Bs s) * ψ x) = ψ x := by
      rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, hv, one_mul]
    rwa [e] at h2
  exact le_antisymm (aux h₁) (aux h₂)

end

section

private lemma mem_nonZeroDivisors_of_isUnit_coe {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]
    (D : Subalgebra R L) {t : D} (ht : IsUnit (t : L)) : t ∈ nonZeroDivisors D := by
  have key : ∀ x : D, x * t = 0 → x = 0 := by
    intro x hx
    apply Subtype.ext
    have h' : (x : L) * (t : L) = 0 := by
      have := congrArg (fun z : D => (z : L)) hx
      simpa using this
    simpa using (ht.mul_left_eq_zero).1 h'
  exact (mem_nonZeroDivisors_iff).2 ⟨fun x hx => key x (by rwa [mul_comm] at hx), key⟩

private lemma map_mem_nonZeroDivisors_of_smooth {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Smooth) {a : A} (ha : a ∈ nonZeroDivisors A) : f a ∈ nonZeroDivisors B := by
  letI := f.toAlgebra
  haveI : Algebra.Smooth A B := hf
  have hreg : IsSMulRegular A a := fun x y hxy => by
    have h0 : a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 ha).1 _ h0)
  have hreg' : IsSMulRegular B (algebraMap A B a) := hreg.of_flat
  have key : ∀ x : B, f a * x = 0 → x = 0 := fun x hx =>
    hreg' (show algebraMap A B a • x = algebraMap A B a • 0 by rw [smul_eq_mul, smul_zero]; exact hx)
  exact mem_nonZeroDivisors_iff.2 ⟨key, fun x hx => key x (by rwa [mul_comm] at hx)⟩

private lemma span_eq_of_sSup_eq (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B]
    (Dv : Subalgebra B (FractionRing B)) {_ : Algebra k Dv}
    (hkD : ∀ c : k, algebraMap k Dv c = algebraMap B Dv (algebraMap k B c)) (hN : IsNoetherianRing Dv) (hIC : IsIntegrallyClosed Dv) (hFT : Algebra.FiniteType k Dv)
    (S₁ S₂ : Set (FractionRing B)) (h₁ : S₁ ⊆ Dv) (h₂ : S₂ ⊆ Dv)
    (hcl₁ : integralClosureOfIdeal (Ideal.span {z : Dv | (z : FractionRing B) ∈ S₁}) =
      ↑(Ideal.span {z : Dv | (z : FractionRing B) ∈ S₁}))
    (hcl₂ : integralClosureOfIdeal (Ideal.span {z : Dv | (z : FractionRing B) ∈ S₂}) =
      ↑(Ideal.span {z : Dv | (z : FractionRing B) ∈ S₂}))
    (t₁ t₂ : B) (hu₁ : IsUnit (algebraMap B (FractionRing B) t₁)) (hu₂ : IsUnit (algebraMap B (FractionRing B) t₂))
    (e : ℕ) (ha : algebraMap B Dv t₁ ^ e ∈ Ideal.span {z : Dv | (z : FractionRing B) ∈ S₁})
    (hb : algebraMap B Dv t₂ ^ e ∈ Ideal.span {z : Dv | (z : FractionRing B) ∈ S₂})
    (hn : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : Dv →+* HahnRing κ,
        (∀ c : k, η (algebraMap B Dv (algebraMap k B c)) = algebraMap k (HahnRing κ) c) →
        η (algebraMap B Dv t₁) ≠ 0 →
        sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ S₁}) =
          sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ S₂})) :
    Submodule.span Dv S₁ = Submodule.span Dv S₂ := by
  apply span_eq_of_ideal_span_eq Dv h₁ h₂
  have hTnz : algebraMap B Dv t₁ * algebraMap B Dv t₂ ∈ nonZeroDivisors Dv := by
    apply mem_nonZeroDivisors_of_isUnit_coe
    rw [Subalgebra.coe_mul]; exact hu₁.mul hu₂
  refine ideal_eq_of_forall_norm_eq k Dv _ _ _ hN hIC hFT hTnz ⟨e, ?_⟩ ⟨e, ?_⟩ hcl₁ hcl₂ ?_
  · rw [mul_pow]; exact Ideal.mul_mem_right _ _ ha
  · rw [mul_pow]; exact Ideal.mul_mem_left _ _ hb
  intro κ _ _ hκ yA
  rw [norm_ideal_span_eq_sSup, norm_ideal_span_eq_sSup]
  refine hn κ hκ (yA.toAlgHom : Dv →+* HahnRing κ) ?_ ?_
  · intro c
    have e' : algebraMap B Dv (algebraMap k B c) = algebraMap k Dv c := by
      exact (hkD c).symm
    rw [e']; exact yA.toAlgHom.commutes c
  · intro h0
    apply yA.2
    have h0' : yA.toAlgHom (algebraMap B Dv t₁) = 0 := h0
    rw [map_mul, h0', zero_mul]

private lemma map_mem_ideal_span_of_mem_span {A K B : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B]
    (X : Subalgebra A K) (G : Set K) (hG : G ⊆ X) (φ : K →+* FractionRing B) (a : A →+* B)
    (hφ : ∀ x : A, φ (algebraMap A K x) = algebraMap B (FractionRing B) (a x))
    (Dv : Subalgebra B (FractionRing B)) (hX : ∀ f ∈ X, φ f ∈ Dv) {x : A}
    (hx : algebraMap A K x ∈ Submodule.span X G) :
    algebraMap B Dv (a x) ∈ Ideal.span {z : Dv | (z : FractionRing B) ∈ φ '' G} := by
  obtain ⟨z, hz, hze⟩ := exists_mem_ideal_of_mem_span X G φ Dv hX hG hx
  have : z = algebraMap B Dv (a x) := Subtype.ext (by rw [hze, hφ]; rfl)
  rw [← this]; exact hz

theorem secondCenter_agree_on_overlap (hO : OverlapNormality.{u}) (k : Type u) [Field k] [PerfectField k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] {𝔞 IS : Ideal A} {ea eb : ℕ} (hea : 1 ≤ ea) (heb : 1 ≤ eb)
    (C : ChartChain A (FractionRing A)) (hC : IsRegularChartChain 𝔞 (𝔞 ^ ea * IS ^ eb) IS C)
    (hJI : GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)))
    {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
    (P : SmoothMapPair k A (FractionRing A) 𝔞 IS B (FractionRing B))
    (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (i' : Fin C.numFirstCharts) (l' : Fin (C.numSecondCharts i'))
    (hnn : Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.firstChart i : Set (FractionRing A))) ∪ P.φ₂ '' (C.firstChart i' : Set (FractionRing A))))
          (P.φ₁ '' Set.range (C.secondGenerator i)) =
        Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.firstChart i : Set (FractionRing A))) ∪ P.φ₂ '' (C.firstChart i' : Set (FractionRing A))))
          (P.φ₂ '' Set.range (C.secondGenerator i')))
    (hpt : (∀ z : FractionRing B, IsIntegral (Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪
          P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A)))) z →
          z ∈ Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪ P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A)))) →
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ η : Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪ P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A)))
          →+* HahnRing κ,
        (∀ c : k, η (algebraMap B _ (algebraMap k B c)) = algebraMap k (HahnRing κ) c) →
        (∀ z : Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪ P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A))),
          (z : FractionRing B) = P.φ₁ (algebraMap _ _ (C.firstGenerator i)) → η z ≠ 0) →
        sSup ((fun z => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ P.φ₁ '' Set.range (C.thirdGenerator i l)}) =
          sSup ((fun z => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ P.φ₂ '' Set.range (C.thirdGenerator i' l')})) :
    Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪ P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A))))
        (P.φ₁ '' Set.range (C.thirdGenerator i l)) =
      Submodule.span (Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪ P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A))))
        (P.φ₂ '' Set.range (C.thirdGenerator i' l')) := by
  obtain ⟨hDic, hNoeth, hFT, hIC, hcl₁, hcl₂⟩ := hO k A 𝔞 IS ea eb hea heb C hC hJI B P i l i' l' hnn
  have hfg : Ideal.span (Set.range C.firstGenerator) = (𝔞 ^ ea * IS ^ eb) * ((𝔞 ^ ea * IS ^ eb) * IS) := hC.1
  have hfnz : ∀ i, C.firstGenerator i ∈ nonZeroDivisors A := hC.2.1
  have htg : ∀ (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (l' : Fin (C.numThirdCharts i l)),
      C.thirdGenerator i l l' ∈ C.secondChart i l ∧ C.thirdGenerator i l l' ∈ nonZeroDivisors (FractionRing A) := hC.2.2.2.1
  obtain ⟨e, he⟩ : ∃ e, ∀ (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)), ∀ s ∈ IS ^ e,
      algebraMap A (FractionRing A) s ∈ Submodule.span (C.secondChart i l) (Set.range (C.thirdGenerator i l)) :=
    hC.2.2.2.2.2.2.1
  have hφ₁ : ∀ x : A, P.φ₁ (algebraMap A (FractionRing A) x) = algebraMap B (FractionRing B) (P.a₁ x) := fun x => by
    simpa using RingHom.congr_fun P.comp_algebraMap₁ x
  have hφ₂ : ∀ x : A, P.φ₂ (algebraMap A (FractionRing A) x) = algebraMap B (FractionRing B) (P.a₂ x) := fun x => by
    simpa using RingHom.congr_fun P.comp_algebraMap₂ x
  have hIS : ∀ i, C.firstGenerator i ∈ IS := by
    intro i
    have h0 : C.firstGenerator i ∈ Ideal.span (Set.range C.firstGenerator) := Ideal.subset_span ⟨i, rfl⟩
    rw [hfg] at h0
    have h1 : (𝔞 ^ ea * IS ^ eb) * ((𝔞 ^ ea * IS ^ eb) * IS) ≤ IS :=
      (Ideal.mul_le_inf.trans inf_le_right).trans (Ideal.mul_le_inf.trans inf_le_right)
    exact h1 h0
  have hD1 : ∀ f ∈ C.secondChart i l, P.φ₁ f ∈ Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪
      P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A))) := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hD2 : ∀ f ∈ C.secondChart i' l', P.φ₂ f ∈ Algebra.adjoin B ((P.φ₁ '' (C.secondChart i l : Set (FractionRing A))) ∪
      P.φ₂ '' (C.secondChart i' l' : Set (FractionRing A))) := fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
  have hG₁ : Set.range (C.thirdGenerator i l) ⊆ C.secondChart i l := by rintro _ ⟨m, rfl⟩; exact (htg i l m).1
  have hG₂ : Set.range (C.thirdGenerator i' l') ⊆ C.secondChart i' l' := by rintro _ ⟨m, rfl⟩; exact (htg i' l' m).1
  refine span_eq_of_sSup_eq k (B := B) _ (fun c => rfl) hNoeth hIC hFT _ _ ?_ ?_ hcl₁ hcl₂ (P.a₁ (C.firstGenerator i)) (P.a₂ (C.firstGenerator i'))
    (IsLocalization.map_units (FractionRing B) (⟨_, map_mem_nonZeroDivisors_of_smooth _ P.smooth₁ (hfnz i)⟩ : nonZeroDivisors B))
    (IsLocalization.map_units (FractionRing B) (⟨_, map_mem_nonZeroDivisors_of_smooth _ P.smooth₂ (hfnz i')⟩ : nonZeroDivisors B))
    e ?_ ?_ ?_
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact hD1 _ (htg i l m).1
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact hD2 _ (htg i' l' m).1
  · rw [← map_pow, ← map_pow]
    exact map_mem_ideal_span_of_mem_span _ _ hG₁ P.φ₁ P.a₁ hφ₁ _ hD1 (he i l _ (Ideal.pow_mem_pow (hIS i) e))
  · rw [← map_pow, ← map_pow]
    exact map_mem_ideal_span_of_mem_span _ _ hG₂ P.φ₂ P.a₂ hφ₂ _ hD2 (he i' l' _ (Ideal.pow_mem_pow (hIS i') e))
  · intro κ _ _ hκ η hk hne
    refine hpt hDic κ hκ η hk (fun z hz => ?_)
    have : z = algebraMap B _ (P.a₁ (C.firstGenerator i)) := Subtype.ext (by rw [hz, hφ₁]; rfl)
    rw [this]; exact hne

end

section

attribute [local instance] globalSectionsAlgebra

def SecondCenterNormAtPoints : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ)
    (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    letI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
    ∀ (hρ : IsRepresentation G.jetSetup.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k G.jetSetup.AmbientFunctionField (G.jetSetup.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ]
    (Ach : ι → Subalgebra k G.jetSetup.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField G.jetSetup.jetData.rank (G.jetSetup.L + G.jetSetup.jetData.rank) G.jetSetup.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k G.jetSetup.AmbientFunctionField) (k₀ d : ℕ) (C : ChartChain Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤))),
    NormInvariantUnderGroupoid G.jetSetup Ach J → JetCoverConditions G.jetSetup G.jetTube hρ F Ach ci cj hh J k₀ d →
    IsRegularChartChain G.towerIdeal (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) (singularLocusIdeal R W) C → ThirdGeneratorsValuative G.jetSetup Ach J d C →
    GeneratorSpansMatchChartSets k (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent) G.reesData C.firstChart (fun i => Set.range (C.secondGenerator i)) →
    GeneratorNormsMatchSections G.jetSetup Ach J d (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.numSecondCharts i)) => C.secondChart i.1 i.2) (fun i => Set.range (C.thirdGenerator i.1 i.2)) →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
      (P : SmoothMapPair k Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) B (FractionRing B)) (β : Fin P.relativeDimension → B),
      (MvPolynomial.eval₂Hom (P.a₁ : Γ(W.scheme, ⊤) →+* B) β).Etale →
      (MvPolynomial.eval₂Hom (P.a₂ : Γ(W.scheme, ⊤) →+* B) β).Etale →
      ∀ (i : Fin C.numFirstCharts) (l : Fin (C.numSecondCharts i)) (i' : Fin C.numFirstCharts) (l' : Fin (C.numSecondCharts i')) (Dv : Subalgebra B (FractionRing B)),
      (∀ f ∈ C.secondChart i l, P.φ₁ f ∈ Dv) → (∀ f ∈ C.secondChart i' l', P.φ₂ f ∈ Dv) →
      (∀ z : FractionRing B, IsIntegral Dv z → z ∈ Dv) →
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : Dv →+* HahnRing κ,
      (∀ c : k, η (algebraMap B Dv (algebraMap k B c)) = algebraMap k (HahnRing κ) c) →
      (∀ z : Dv, (z : FractionRing B) = P.φ₁ (algebraMap _ _ (C.firstGenerator i)) → η z ≠ 0) →
      sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ P.φ₁ '' Set.range (C.thirdGenerator i l)}) =
        sSup ((fun z : Dv => hahnNorm (η z)) '' {z | (z : FractionRing B) ∈ P.φ₂ '' Set.range (C.thirdGenerator i' l')})

private lemma span_eq_away_comp {B Bs : Type u} [CommRing B] [CommRing Bs] [Algebra B Bs] (s : B) [IsLocalization.Away s Bs]
    {K : Type u} [CommRing K] (φ₁ φ₂ : K →+* FractionRing B) (X₁ X₂ G₁ G₂ : Set K)
    (h₁ : ∀ x ∈ φ₁ '' G₁, algebraMap B (FractionRing B) s * x ∈
      Submodule.span (Algebra.adjoin B (φ₁ '' X₁ ∪ φ₂ '' X₂)) (φ₂ '' G₂))
    (h₂ : ∀ x ∈ φ₂ '' G₂, algebraMap B (FractionRing B) s * x ∈
      Submodule.span (Algebra.adjoin B (φ₁ '' X₁ ∪ φ₂ '' X₂)) (φ₁ '' G₁)) :
    Submodule.span (Algebra.adjoin Bs ((fractionRingMap s Bs).comp φ₁ '' X₁ ∪ (fractionRingMap s Bs).comp φ₂ '' X₂))
        ((fractionRingMap s Bs).comp φ₁ '' G₁) =
      Submodule.span (Algebra.adjoin Bs ((fractionRingMap s Bs).comp φ₁ '' X₁ ∪ (fractionRingMap s Bs).comp φ₂ '' X₂))
        ((fractionRingMap s Bs).comp φ₂ '' G₂) := by
  have hU : ⇑((fractionRingMap s Bs).comp φ₁) '' X₁ ∪ ⇑((fractionRingMap s Bs).comp φ₂) '' X₂ =
      ⇑(fractionRingMap s Bs) '' (φ₁ '' X₁ ∪ φ₂ '' X₂) := by
    rw [Set.image_union, RingHom.coe_comp, RingHom.coe_comp, Set.image_comp, Set.image_comp]
  have hG₁ : ⇑((fractionRingMap s Bs).comp φ₁) '' G₁ = ⇑(fractionRingMap s Bs) '' (φ₁ '' G₁) := by
    rw [RingHom.coe_comp, Set.image_comp]
  have hG₂ : ⇑((fractionRingMap s Bs).comp φ₂) '' G₂ = ⇑(fractionRingMap s Bs) '' (φ₂ '' G₂) := by
    rw [RingHom.coe_comp, Set.image_comp]
  rw [hU, hG₁, hG₂]
  exact span_eq_away_of_mul_mem s (fractionRingMap s Bs) (fractionRingMap_algebraMap s Bs) _ _ _ h₁ h₂

theorem secondCenter_clause_of_overlap_of_norm (h2 : SecondCenterNormAtPoints.{u}) (hO : OverlapNormality.{u}) : RefinedSpansAgreeForSmoothPairs.{u} := by
  intro k _ _ _ p _ _ j R W w G hρ F ι Λ _ _ Ach ci cj hh J k₀ d C hNI hJC hC hTV hGS hGN hJI B _ _ _ _ P y _ hrk hgen
  classical
  haveI : Algebra.FiniteType k Γ(W.scheme, ⊤) := LocalDimension.finiteType_globalSections_of_isAffine W G.isAffine
  haveI : AlgebraicGeometry.IsReduced W.scheme := W.3
  haveI : _root_.IsReduced Γ(W.scheme, ⊤) := inferInstance
  
  have core : ∀ (B' : Type u) [CommRing B'] [Algebra k B'] [Algebra.FiniteType k B'] [IsReduced B']
      (P' : SmoothMapPair k Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) B'
        (FractionRing B')) (β : Fin P'.relativeDimension → B'),
      (MvPolynomial.eval₂Hom (P'.a₁ : Γ(W.scheme, ⊤) →+* B') β).Etale →
      (MvPolynomial.eval₂Hom (P'.a₂ : Γ(W.scheme, ⊤) →+* B') β).Etale →
      (∀ i i' : Fin C.numFirstCharts,
        Submodule.span (Algebra.adjoin B' ((P'.φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            P'.φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤)))))
          (P'.φ₁ '' Set.range (C.secondGenerator i)) =
        Submodule.span (Algebra.adjoin B' ((P'.φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            P'.φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤)))))
          (P'.φ₂ '' Set.range (C.secondGenerator i'))) →
      ∀ (y' : Ideal B') [y'.IsPrime], RefinedGeneratorSpansAgreeNear C y' P'.φ₁ P'.φ₂ := by
    intro B' _ _ _ _ P' β het₁ het₂ hnn' y' _ i l i' l'
    have heq := secondCenter_agree_on_overlap hO k G.one_le_idealExponent G.one_le_singularExponent C hC hJI P' i l i' l'
      (hnn' i i') (fun hDic κ _ _ hκ η hk hc => h2 k p j R W w G hρ F ι Λ Ach ci cj hh J k₀ d C hNI hJC hC hTV hGS hGN hJI
        B' P' β het₁ het₂ i l i' l' _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
        (fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)) hDic κ hκ η hk hc)
    refine ⟨1, fun h1 => (‹y'.IsPrime›.ne_top) ((Ideal.eq_top_iff_one _).2 h1), fun x hx => ?_, fun x hx => ?_⟩
    · rw [one_smul]
      change x ∈ Submodule.span _ _
      rw [← heq]; exact hx
    · rw [one_smul]
      change x ∈ Submodule.span _ _
      rw [heq]; exact hx
  
  choose sf hsf hsf1 hsf2 using fun ii : Fin C.numFirstCharts × Fin C.numFirstCharts => hgen ii.1 ii.2
  obtain ⟨s₀, hs₀def⟩ : ∃ s : B, s = ∏ ii, sf ii := ⟨_, rfl⟩
  have hs₀ : s₀ ∉ y := by
    have : s₀ ∈ y.primeCompl := hs₀def ▸ Submonoid.prod_mem _ (fun ii _ => hsf ii)
    exact this
  haveI : (y.map (algebraMap B (Localization.Away s₀))).IsPrime := isPrime_map_away s₀ _ y hs₀
  haveI : Algebra.FiniteType k (Localization.Away s₀) := finiteType_away s₀
  haveI : Nontrivial (Localization.Away s₀) := nontrivial_away s₀ _ y hs₀
  have hnn₁ : ∀ i i' : Fin C.numFirstCharts,
      Submodule.span (Algebra.adjoin (Localization.Away s₀) (((P.away s₀ y hs₀).φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
          (P.away s₀ y hs₀).φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤)))))
        ((P.away s₀ y hs₀).φ₁ '' Set.range (C.secondGenerator i)) =
      Submodule.span (Algebra.adjoin (Localization.Away s₀) (((P.away s₀ y hs₀).φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
          (P.away s₀ y hs₀).φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤)))))
        ((P.away s₀ y hs₀).φ₂ '' Set.range (C.secondGenerator i')) := by
    intro i i'
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sf (Finset.mem_univ (i, i'))
    have hs : algebraMap B (FractionRing B) s₀ = algebraMap B (FractionRing B) c * algebraMap B (FractionRing B) (sf (i, i')) := by
      rw [hs₀def, hc, mul_comm, map_mul]
    rw [SmoothMapPair.away_φ₁, SmoothMapPair.away_φ₂]
    apply span_eq_away_comp
    · intro x hx
      have h := hsf1 (i, i') x (Submodule.subset_span hx)
      have h' : c • (sf (i, i') • x) ∈ Submodule.span (Algebra.adjoin B (P.φ₁ '' (C.firstChart i : Set _) ∪
          P.φ₂ '' (C.firstChart i' : Set _))) (P.φ₂ '' Set.range (C.secondGenerator i')) :=
        Submodule.smul_of_tower_mem _ c h
      rwa [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← hs] at h'
    · intro x hx
      have h := hsf2 (i, i') x (Submodule.subset_span hx)
      have h' : c • (sf (i, i') • x) ∈ Submodule.span (Algebra.adjoin B (P.φ₁ '' (C.firstChart i : Set _) ∪
          P.φ₂ '' (C.firstChart i' : Set _))) (P.φ₁ '' Set.range (C.secondGenerator i)) :=
        Submodule.smul_of_tower_mem _ c h
      rwa [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← hs] at h'
  
  obtain ⟨β, h, hh, het₁, het₂⟩ := GroupoidSmoothness.exists_etale_coordinates k Γ(W.scheme, ⊤) (Localization.Away s₀)
    _ _ (P.away s₀ y hs₀).smooth₁ (P.away s₀ y hs₀).smooth₂ (y.map (algebraMap B (Localization.Away s₀)))
    P.relativeDimension
    (by haveI := (P.away s₀ y hs₀).free₁.1; rw [Module.finrank_baseChange]; exact (P.away s₀ y hs₀).free₁.2)
    (by haveI := (P.away s₀ y hs₀).free₂.1; rw [Module.finrank_baseChange]; exact (P.away s₀ y hs₀).free₂.2)
    (rank_or_infinite_away s₀ _ y hs₀ hrk)
  haveI : (Ideal.map (algebraMap (Localization.Away s₀) (Localization.Away h))
    (y.map (algebraMap B (Localization.Away s₀)))).IsPrime := isPrime_map_away h _ _ hh
  haveI : Algebra.FiniteType k (Localization.Away h) := finiteType_away h
  have hnn₂ : ∀ i i' : Fin C.numFirstCharts,
      Submodule.span (Algebra.adjoin (Localization.Away h)
          ((((P.away s₀ y hs₀).away h _ hh).φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
          ((P.away s₀ y hs₀).away h _ hh).φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤)))))
        (((P.away s₀ y hs₀).away h _ hh).φ₁ '' Set.range (C.secondGenerator i)) =
      Submodule.span (Algebra.adjoin (Localization.Away h)
          ((((P.away s₀ y hs₀).away h _ hh).φ₁ '' (C.firstChart i : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
          ((P.away s₀ y hs₀).away h _ hh).φ₂ '' (C.firstChart i' : Set (FractionRing Γ(W.scheme, ⊤)))))
        (((P.away s₀ y hs₀).away h _ hh).φ₂ '' Set.range (C.secondGenerator i')) := by
    intro i i'
    rw [SmoothMapPair.away_φ₁ (P.away s₀ y hs₀), SmoothMapPair.away_φ₂ (P.away s₀ y hs₀)]
    have e := hnn₁ i i'
    apply span_eq_away_comp
    · intro x hx
      rw [← Algebra.smul_def, ← e]
      exact Submodule.smul_of_tower_mem _ h (Submodule.subset_span hx)
    · intro x hx
      rw [← Algebra.smul_def, e]
      exact Submodule.smul_of_tower_mem _ h (Submodule.subset_span hx)
  have hét₁ : (MvPolynomial.eval₂Hom (((P.away s₀ y hs₀).away h _ hh).a₁ : Γ(W.scheme, ⊤) →+* Localization.Away h)
      (fun m => algebraMap (Localization.Away s₀) (Localization.Away h) (β m))).Etale := by
    have e : MvPolynomial.eval₂Hom (((P.away s₀ y hs₀).away h _ hh).a₁ : Γ(W.scheme, ⊤) →+* Localization.Away h)
        (fun m => algebraMap (Localization.Away s₀) (Localization.Away h) (β m)) =
        (algebraMap (Localization.Away s₀) (Localization.Away h)).comp
          (MvPolynomial.eval₂Hom ((P.away s₀ y hs₀).a₁ : Γ(W.scheme, ⊤) →+* Localization.Away s₀) β) :=
      (MvPolynomial.comp_eval₂Hom _ _ _).symm
    rw [e]; exact het₁
  have hét₂ : (MvPolynomial.eval₂Hom (((P.away s₀ y hs₀).away h _ hh).a₂ : Γ(W.scheme, ⊤) →+* Localization.Away h)
      (fun m => algebraMap (Localization.Away s₀) (Localization.Away h) (β m))).Etale := by
    have e : MvPolynomial.eval₂Hom (((P.away s₀ y hs₀).away h _ hh).a₂ : Γ(W.scheme, ⊤) →+* Localization.Away h)
        (fun m => algebraMap (Localization.Away s₀) (Localization.Away h) (β m)) =
        (algebraMap (Localization.Away s₀) (Localization.Away h)).comp
          (MvPolynomial.eval₂Hom ((P.away s₀ y hs₀).a₂ : Γ(W.scheme, ⊤) →+* Localization.Away s₀) β) :=
      (MvPolynomial.comp_eval₂Hom _ _ _).symm
    rw [e]; exact het₂
  have h₂ := core (Localization.Away h) ((P.away s₀ y hs₀).away h _ hh)
    (fun m => algebraMap (Localization.Away s₀) (Localization.Away h) (β m)) hét₁ hét₂ hnn₂
    (Ideal.map (algebraMap (Localization.Away s₀) (Localization.Away h)) (y.map (algebraMap B (Localization.Away s₀))))
  rw [SmoothMapPair.away_φ₁ (P.away s₀ y hs₀), SmoothMapPair.away_φ₂ (P.away s₀ y hs₀)] at h₂
  have h₁ := secondCenterClause_of_away h (Localization.Away h) C _ hh _ _ h₂
  rw [SmoothMapPair.away_φ₁, SmoothMapPair.away_φ₂] at h₁
  exact secondCenterClause_of_away s₀ (Localization.Away s₀) C y hs₀ _ _ h₁

theorem secondCenter_norm_at_points : SecondCenterNormAtPoints.{u} := by
  intro k _ _ _ p _ _ j R W w G
  exact fun _ _ ι _ _ _ Ach _ _ _ J _ d C hNI _ hC _ _ hGN _ => norm_eq_at_point k p j R W w G ι Ach J d C hNI hC hGN

theorem secondCenter_clause_of_overlap (hO : OverlapNormality.{u}) : RefinedSpansAgreeForSmoothPairs.{u} := by
  exact secondCenter_clause_of_overlap_of_norm secondCenter_norm_at_points hO

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
